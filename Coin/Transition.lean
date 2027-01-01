module

public import Coin.Repair

/-!
# The transition lemma

From a candidate f with an error bound D we go to a candidate f' with an error bound D'. The metric
certificate for f and the strong candidate e controls how f, f' and the other candidates compare.
-/

@[expose] public section

open MeasureTheory

namespace MetricVoting

/-- Averaging over three related thresholds. -/
theorem exists_threshold {M A : ℝ → ℝ} (hM : Monotone M) (hA : Antitone A) {a c : ℝ} (ha : 0 < a)
    (h : ∫ z in 0..2 * a, (M z + A z) < a * c) :
    ∃ z, 0 < z ∧ z < a ∧ M z + A z + 1 / 2 * (M (3 / 2 * a + z / 2) + A (3 / 2 * a + z / 2)) +
      1 / 2 * (M (3 / 2 * a - z / 2) + A (3 / 2 * a - z / 2)) ≤ c := by
  by_contra! hc
  have hi (u v : ℝ) : IntervalIntegrable (fun z ↦ M z + A z) volume u v :=
    hM.intervalIntegrable.add hA.intervalIntegrable
  have hi1 : IntervalIntegrable (fun z ↦ M (3 / 2 * a + z / 2) + A (3 / 2 * a + z / 2))
      volume 0 a :=
    (Monotone.intervalIntegrable fun x y hxy ↦ hM (by linarith)).add
      (Antitone.intervalIntegrable fun x y hxy ↦ hA (by linarith))
  have hi2 : IntervalIntegrable (fun z ↦ M (3 / 2 * a - z / 2) + A (3 / 2 * a - z / 2))
      volume 0 a :=
    (Antitone.intervalIntegrable fun x y hxy ↦ hM (by linarith)).add
      (Monotone.intervalIntegrable fun x y hxy ↦ hA (by linarith))
  have h1 : ∫ _ in 0..a, c ≤ ∫ z in 0..a, (M z + A z +
      1 / 2 * (M (3 / 2 * a + z / 2) + A (3 / 2 * a + z / 2)) +
      1 / 2 * (M (3 / 2 * a - z / 2) + A (3 / 2 * a - z / 2))) :=
    intervalIntegral.integral_mono_on_of_le_Ioo ha.le (by simp)
      (((hi 0 a).add (hi1.const_mul _)).add (hi2.const_mul _)) fun z hz ↦ (hc z hz.1 hz.2).le
  rw [intervalIntegral.integral_add ((hi 0 a).add (hi1.const_mul _)) (hi2.const_mul _),
    intervalIntegral.integral_add (hi 0 a) (hi1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_div (fun z ↦ M z + A z) two_ne_zero,
    intervalIntegral.integral_comp_sub_div (fun z ↦ M z + A z) two_ne_zero, intervalIntegral.integral_const] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a (2 * a)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi a (3 / 2 * a)) (hi (3 / 2 * a) (2 * a))] at h
  rw [show 3 / 2 * a + 0 / 2 = 3 / 2 * a by ring, show 3 / 2 * a + a / 2 = 2 * a by ring,
    show 3 / 2 * a - 0 / 2 = 3 / 2 * a by ring, show 3 / 2 * a - a / 2 = a by ring] at h1
  simp only [smul_eq_mul, sub_zero] at h1
  linarith

variable {C V : Type*} [Fintype V] [Fintype C]

omit [Fintype C] in
theorem Ballots.wt_not (E : Ballots C V) (A : V → Prop) :
    wt E.mass (fun v ↦ ¬ A v) = 1 - wt E.mass A := by
  rw [← E.total]
  unfold wt
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by by_cases h : A v <;> simp [h]

namespace Certificate

variable {E : Ballots C V} (K : Certificate E)

/-- The share of voters at distance at least z from o. -/
noncomputable def far (z : ℝ) : ℝ := wt E.mass fun v ↦ z ≤ K.t v

/-- A function whose integral is small when the pair e, f is bad. -/
noncomputable def gap (e f : C) (z : ℝ) : ℝ :=
  (E.p e (K.near z) + E.p f (K.near z)) + (2 * K.far z - 2)

theorem one_le_q_add_far (z : ℝ) : 1 ≤ E.q (K.near z) + K.far z :=
  E.one_le_add fun v ↦ by
    rw [K.mem_near]
    exact (lt_or_ge (K.x (E.top v)) z).imp_right fun h ↦ h.trans (K.x_top_le v)

theorem integral_gap_le {e f : C} {ε δ : ℝ} (hδ : 0 ≤ δ) (hK : 2 - ε < K.mean e + K.mean f)
    (hq : ∀ S, E.q S - δ ≤ E.p e S) (he : K.x e ≤ 3) (hf : K.x f ≤ 3) :
    ∫ z in 0..K.x f, K.gap e f z ≤ ε + 3 * δ := by
  obtain ⟨B, hB, hx, ht⟩ := K.exists_bound
  have hx' (i : C) : K.x i ≤ B + 3 := by linarith [hx i]
  have hT : HasInt (B + 3) K.far (∑ v, E.mass v * K.t v) :=
    ⟨integrable_above E.nonneg _ _ _, integral_above E.nonneg K.t_nonneg fun v ↦ by
      linarith [ht v]⟩
  have h1 : HasInt (B + 3) (K.gap e f) _ :=
    ((K.hasInt_p hx' e).add (K.hasInt_p hx' f)).add ((hT.mul 2).sub (.const (B + 3) 2))
  have hi (u v : ℝ) : IntervalIntegrable (K.gap e f) volume u v :=
    ((Monotone.intervalIntegrable fun x y hxy ↦ E.p_mono _ (K.near_mono hxy)).add
      (Monotone.intervalIntegrable fun x y hxy ↦ E.p_mono _ (K.near_mono hxy))).add
      (((antitone_above E.nonneg _).intervalIntegrable.const_mul 2).sub (by simp))
  have hfar (z : ℝ) : 0 ≤ K.far z := wt_nonneg E.nonneg _
  have h2 : ∫ _ in K.x f..3, -δ ≤ ∫ z in K.x f..3, K.gap e f z :=
    intervalIntegral.integral_mono_on_of_le_Ioo hf (by simp) (hi _ _) fun z hz ↦ by
      have h3 := hq (K.near z)
      have h4 := K.one_le_q_add_far z
      unfold gap
      rw [E.p_of_mem (K.mem_near.2 hz.1)]
      linarith [hfar z]
  have h3 : ∫ _ in 3..B + 3, (0 : ℝ) ≤ ∫ z in 3..B + 3, K.gap e f z :=
    intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (by simp) (hi _ _) fun z hz ↦ by
      unfold gap
      rw [E.p_of_mem (K.mem_near.2 (he.trans_lt hz.1)),
        E.p_of_mem (K.mem_near.2 (hf.trans_lt hz.1))]
      linarith [hfar z]
  have h4 := h1.2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (K.x f)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (K.x f) 3) (hi _ _)] at h4
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero, mul_neg] at h2 h3
  have h5 := K.total
  have h6 := mul_nonneg (K.x_nonneg f) hδ
  linarith

end Certificate

variable {E : Ballots C V} {ε δ D : ℝ} {e f : C}

theorem transition (hE : Bad E ε) (he : Strong E δ e) (hε : 0 < ε) (hεδ : ε ≤ δ)
    (hf : HasBound E D f) (hδ : δ ≤ 1 / 2 ^ 32) (hD : D ≤ 1 / 2 ^ 32)
    (hh : E.rho f e ≤ 1 / 2 ^ 32) :
    ∃ (f' : C) (D' Δ : ℝ), HasBound E D' f' ∧ Δ = D - D' + 20 * δ ∧ δ ≤ Δ ∧
      E.rho f' f ≤ 2 ^ 28 * Δ ∧ E.rho f' e ≤ D' + 2 ^ 28 * Δ ∧ D - 2 ^ 28 * Δ ≤ E.rho f e ∧
      ∀ i, E.rho f i < D - 2 ^ 28 * Δ →
        wt E.mass (fun v ↦ ¬ E.rank v f' < E.rank v i) ≤ 2 ^ 28 * Δ := by
  classical
  obtain ⟨K, hK⟩ := hE e f
  have hδ0 : 0 < δ := hε.trans_le hεδ
  have hD0 := hf.nonneg
  have hh0 := E.rho_nonneg f e
  norm_num at hδ hD hh
  -- distances of e and f
  obtain ⟨hxe, hme⟩ := K.mean_le hδ0.le (by linarith) he.le
  have hfs : Strong E (δ + E.rho f e) f := he.of_rho
  obtain ⟨hxf, -⟩ := K.mean_le (add_nonneg hδ0.le hh0) (by linarith) hfs.le
  have hxf1 : 1 - 4 * δ ≤ K.x f := by
    have : K.mean f ≤ K.x f := by
      calc K.mean f ≤ ∑ v, E.mass v * K.x f := Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left (K.u_le le_rfl) (E.nonneg v)
        _ = K.x f := by rw [← Finset.sum_mul, E.total, one_mul]
    linarith
  -- lower bounds for the gap
  have hT (z : ℝ) := K.one_le_q_add_far z
  have hgsmall (z : ℝ) (hz : E.q (K.near z) ≤ 1 / 8) : K.gap e f z ≥ -δ := by
    have h1 := he (K.near z)
    have h2 := hf.small _ hz
    have h3 := E.q_nonneg (K.near z)
    rw [min_eq_left (by linarith)] at h1
    unfold Certificate.gap
    linarith [hT z]
  have hgmid (z : ℝ) (hz : 1 / 8 < E.q (K.near z)) (hz' : E.q (K.near z) < 7 / 8) :
      1 / 8192 ≤ K.gap e f z := by
    have h1 := he (K.near z)
    have h2 := hfs (K.near z)
    have h3 : 1 / 8 ≤ min (E.q (K.near z)) (1 - E.q (K.near z)) := le_min hz.le (by linarith)
    unfold Certificate.gap
    linarith [hT z]
  have hglarge (z : ℝ) (hz : 7 / 8 ≤ E.q (K.near z)) :
      1 / 2048 * (1 - E.q (K.near z)) + 2 * (K.far z - (1 - E.q (K.near z))) ≤
        K.gap e f z + D + δ := by
    have h1 := he (K.near z)
    have h2 := hf.large _ hz
    rw [min_eq_right (by linarith)] at h1
    unfold Certificate.gap
    linarith
  have hg (z : ℝ) : 0 ≤ K.gap e f z + D + δ := by
    rcases le_or_gt (E.q (K.near z)) (1 / 8) with h | h
    · linarith [hgsmall z h]
    · rcases lt_or_ge (E.q (K.near z)) (7 / 8) with h' | h'
      · linarith [hgmid z h h']
      · linarith [hglarge z h', E.q_le_one (K.near z), hT z]
  -- the thresholds
  obtain ⟨z, hz0, hza, hz⟩ := exists_threshold (a := K.x f / 2) (c := 16 * δ)
    (M := fun z ↦ E.p e (K.near z) + E.p f (K.near z)) (A := fun z ↦ 2 * K.far z - 2)
    (fun x y hxy ↦ add_le_add (E.p_mono _ (K.near_mono hxy)) (E.p_mono _ (K.near_mono hxy)))
    (fun x y hxy ↦ sub_le_sub_right (mul_le_mul_of_nonneg_left
      (antitone_above E.nonneg K.t hxy) zero_le_two) _) (by linarith) (by
        have := K.integral_gap_le hδ0.le hK he.le hxe hxf
        rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
        refine this.trans_lt ?_
        nlinarith)
  change K.gap e f z + 1 / 2 * K.gap e f (3 / 2 * (K.x f / 2) + z / 2) +
    1 / 2 * K.gap e f (3 / 2 * (K.x f / 2) - z / 2) ≤ 16 * δ at hz
  obtain ⟨y, hy⟩ : ∃ y, y = 3 / 2 * (K.x f / 2) + z / 2 := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = 3 / 2 * (K.x f / 2) - z / 2 := ⟨_, rfl⟩
  rw [← hy, ← hy'] at hz
  have hgy := hg y
  have hgy' := hg y'
  have hgz := hg z
  have hsmall : E.q (K.near z) ≤ 1 / 8 := by
    by_contra! h
    rcases lt_or_ge (E.q (K.near z)) (7 / 8) with h' | h'
    · linarith [hgmid z h h']
    · have h1 := hf.large _ h'
      have h2 : E.p f (K.near z) ≤ K.far y' := wt_mono E.nonneg fun v hv ↦ by
        have h3 := K.u_lt.2 hv
        have h4 := K.x_le f v
        linarith
      have h3 : E.q (K.near z) ≤ E.q (K.near y') := E.q_mono (K.near_mono (by linarith))
      have h4 := hglarge y' (h'.trans h3)
      have h5 := E.q_le_one (K.near y')
      linarith
  have h1 := he (K.near z)
  have h2 := hf.small _ hsmall
  have hQ0 := E.q_nonneg (K.near z)
  rw [min_eq_left (by linarith)] at h1
  have h3 : E.p e (K.near z) + E.p f (K.near z) - 2 * E.q (K.near z) ≤ K.gap e f z := by
    unfold Certificate.gap
    linarith [hT z]
  obtain ⟨J, f', hf', -, hreach⟩ := repair he hδ0.le (S := K.near z)
    ⟨K.o, K.mem_near.2 (by rwa [K.x_o])⟩ (by linarith)
  have hJ0 := E.q_nonneg J
  obtain ⟨D', hD'⟩ : ∃ D', D' = E.p e (K.near z) - (1 + 1 / 16384) * E.q (K.near z) -
    1 / 16384 * E.q J + 2 * δ := ⟨_, rfl⟩
  rw [← hD'] at hf'
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = D - D' + 20 * δ := ⟨_, rfl⟩
  have h41 : 1 / 16384 * (E.p f (K.near z) + E.q J) + 1 / 2 * (K.gap e f y + D + δ) +
      1 / 2 * (K.gap e f y' + D + δ) + δ ≤ Δ := by linarith
  have hp0 := E.p_nonneg f (K.near z)
  have hrho (i : C) : E.rho f' i ≤ E.p i (K.near z) + 8192 * E.q J := by
    refine (wt_le_add E.nonneg (D := fun v ↦ ¬ E.Reach f' (K.near z) v) fun v hv ↦ ?_).trans
      (add_le_add le_rfl hreach)
    by_cases h : E.Reach f' (K.near z) v
    · obtain ⟨j, hj, hj'⟩ := h
      exact .inl ⟨j, hj, hv.le.trans hj'⟩
    · exact .inr h
  refine ⟨f', D', Δ, hf', hΔ, by linarith, by linarith [hrho f], by linarith [hrho e], ?_⟩
  by_cases hDΔ : D ≤ 2 ^ 28 * Δ
  · exact ⟨by linarith, fun i hi ↦ by linarith [E.rho_nonneg f i]⟩
  rw [not_le] at hDΔ
  have hlarge {y : ℝ} (hy : 1 / 2 * (K.gap e f y + D + δ) ≤ Δ) : 7 / 8 ≤ E.q (K.near y) := by
    by_contra! h
    rcases le_or_gt (E.q (K.near y)) (1 / 8) with h' | h'
    · linarith [hgsmall y h']
    · linarith [hgmid y h' h]
  have hy1 : 1 / 2 * (K.gap e f y + D + δ) ≤ Δ := by linarith
  have hy1' : 1 / 2 * (K.gap e f y' + D + δ) ≤ Δ := by linarith
  have h42 := hglarge y (hlarge hy1)
  have h42' := hglarge y' (hlarge hy1')
  have h4 := hT y
  have h4' := hT y'
  have h5 := E.q_le_one (K.near y)
  have h5' := E.q_le_one (K.near y')
  have h6 := he.le (K.near y)
  have h7 : K.gap e f y = E.p e (K.near y) + E.p f (K.near y) + (2 * K.far y - 2) := rfl
  have h44 : D - 7 * 1024 * Δ ≤ 1 - E.p f (K.near y) := by
    have : 0 ≤ K.far y := wt_nonneg E.nonneg _
    linarith
  have h8 : 1 - E.p f (K.near y) ≤ E.rho f e + (1 - E.p e (K.near y)) := by
    simp only [Ballots.p]
    rw [← E.wt_not, ← E.wt_not]
    refine wt_le_add E.nonneg fun v hv ↦ ?_
    by_cases h : E.Reach e (K.near y) v
    · obtain ⟨j, hj, hj'⟩ := h
      exact .inl (hj'.trans_lt (not_le.1 fun h ↦ hv ⟨j, hj, h⟩))
    · exact .inr h
  refine ⟨by linarith, fun i hi ↦ ?_⟩
  have hiy : i ∉ K.near y := fun hiy ↦ by
    have : 1 - E.p f (K.near y) ≤ E.rho f i := by
      simp only [Ballots.p]
      rw [← E.wt_not]
      exact wt_mono E.nonneg fun v hv ↦ not_le.1 fun h ↦ hv ⟨i, hiy, h⟩
    linarith
  rw [K.mem_near, not_lt] at hiy
  have h9 : wt E.mass (fun v ↦ ¬ E.rank v f' < E.rank v i) ≤ K.far y' + 8192 * E.q J := by
    refine (wt_le_add E.nonneg (D := fun v ↦ ¬ E.Reach f' (K.near z) v) fun v hv ↦ ?_).trans
      (add_le_add le_rfl hreach)
    by_cases h : E.Reach f' (K.near z) v
    · obtain ⟨j, hj, hj'⟩ := h
      have h10 := K.le v i j ((not_lt.1 hv).trans hj')
      have h11 := K.mem_near.1 hj
      exact .inl (by linarith)
    · exact .inr h
  linarith

end MetricVoting
