module

public import Coin.Certificate
public import Coin.Pair

/-!
# Consequences of a counterexample

Suppose that every pair a, b has a certificate that makes it bad. Then some candidate reaches every
set S clearly more often than S has a first place, and any two candidates with a similar property
have a common superior.
-/

@[expose] public section

namespace MetricVoting

variable {C V : Type*} [Fintype C] [Fintype V] {E : Ballots C V} {ε δ : ℝ}

/-- Every pair has a certificate with mean u(a) + mean u(b) close to 2. -/
def Bad (E : Ballots C V) (ε : ℝ) : Prop :=
  ∀ a b, ∃ K : Certificate E, 2 - ε < K.mean a + K.mean b

omit [Fintype C] in
/-- Candidate c reaches every S more often than S has a first place, up to an error δ. -/
def Strong (E : Ballots C V) (δ : ℝ) (c : C) : Prop :=
  ∀ S : Finset C, E.q S + 1 / 1024 * min (E.q S) (1 - E.q S) - δ ≤ E.p c S

omit [Fintype C] in
theorem Strong.le {c : C} (h : Strong E δ c) (S : Finset C) : E.q S - δ ≤ E.p c S := by
  have := h S
  have : 0 ≤ min (E.q S) (1 - E.q S) := le_min (E.q_nonneg S) (by linarith [E.q_le_one S])
  linarith

omit [Fintype C] in
theorem Strong.of_rho {c e : C} (h : Strong E δ e) : Strong E (δ + E.rho c e) c := fun S ↦ by
  have := h S
  have := E.p_ge c e S
  linarith

theorem exists_strong [Nonempty C] (hE : Bad E ε) (hε : 0 < ε) :
    ∃ e, Strong E (4096 * ε) e := by
  classical
  have hq1 : ∑ j, E.score j = 1 := by rw [← E.q_eq_sum, E.q_univ]
  obtain ⟨σ, W, -, -, hσ, hσW, htot, hS⟩ := partial_veto E.rank E.mass E.nonneg _ Finset.univ rfl
    Finset.univ_nonempty E.score E.score_nonneg (by simp) (3 / 4) (by norm_num)
    (by rw [E.total, hq1]; norm_num)
  rw [E.total, hq1] at htot
  obtain ⟨a, b, ha, hb, hab⟩ := exists_pair E (R := fun j ↦ 4 * σ j)
    (fun j ↦ by linarith [hσ j]) (by rw [← Finset.mul_sum, htot]; norm_num)
  have hmem {c : C} (h : 0 < 4 * σ c) : c ∈ W := by
    by_contra hc
    rw [hσW c hc] at h
    simp at h
  -- the first part of the veto
  have h1 (S : Finset C) : E.q S ≤ 3 / 4 * (wt E.mass fun v ↦ E.Reach a S v ∧ E.Reach b S v) +
      1 / 4 * ∑ j ∈ S, 4 * σ j := by
    have h2 := hS S
    have h3 : (wt E.mass fun v ↦ ∃ j ∈ S, ∀ c ∈ W, E.rank v c ≤ E.rank v j) ≤
        wt E.mass fun v ↦ E.Reach a S v ∧ E.Reach b S v :=
      wt_mono E.nonneg fun v ⟨j, hj, h⟩ ↦ ⟨⟨j, hj, h a (hmem ha)⟩, ⟨j, hj, h b (hmem hb)⟩⟩
    rw [Finset.sum_sub_distrib, ← E.q_eq_sum] at h2
    rw [← Finset.mul_sum]
    linarith
  have h2 (S : Finset C) : E.q S + 1 / 1024 * min (E.q S) (1 - E.q S) ≤
      wt E.mass fun v ↦ E.Reach a S v ∨ E.Reach b S v := by
    have h3 := h1 S
    have h4 := hab S
    have h5 : (wt E.mass fun v ↦ E.Reach a S v ∧ E.Reach b S v) ≤
      wt E.mass fun v ↦ E.Reach a S v ∨ E.Reach b S v := wt_mono E.nonneg fun v h ↦ .inl h.1
    have h6 := E.q_nonneg S
    have h7 := E.q_le_one S
    have h8 := E.wt_le_one fun v ↦ E.Reach a S v ∨ E.Reach b S v
    have h9 : 0 ≤ ∑ j ∈ S, 4 * σ j := Finset.sum_nonneg fun j _ ↦ by linarith [hσ j]
    have h10 := min_le_left (E.q S) (1 - E.q S)
    have h11 := min_le_right (E.q S) (1 - E.q S)
    rcases min_cases (∑ j ∈ S, 4 * σ j) (1 - ∑ j ∈ S, 4 * σ j) with h | h <;> rw [h.1] at h4 <;>
      linarith
  obtain ⟨K, hK⟩ := hE a b
  obtain ⟨B, hB, hx, -⟩ := K.exists_bound
  have hu (c : C) (v : V) : K.u c v ≤ B := (K.u_le le_rfl).trans (hx c)
  have hmax := Certificate.hasInt_below (E := E) (y := fun v ↦ max (K.u a v) (K.u b v)) (B := B + 3)
    (fun v ↦ le_max_of_le_left (K.u_nonneg a v)) fun v ↦ by
      have := max_le (hu a v) (hu b v)
      linarith
  have hmin := Certificate.hasInt_below (E := E) (y := fun v ↦ min (K.u a v) (K.u b v)) (B := B + 3)
    (fun v ↦ le_min (K.u_nonneg a v) (K.u_nonneg b v)) fun v ↦ by
      have := (min_le_left _ (K.u b v)).trans (hu a v)
      linarith
  have hx' (i : C) : K.x i ≤ B + 3 := by linarith [hx i]
  simp only [max_lt_iff, min_lt_iff, K.u_lt] at hmax hmin
  have hsum : ∑ v, E.mass v * max (K.u a v) (K.u b v) + ∑ v, E.mass v * min (K.u a v) (K.u b v) =
      K.mean a + K.mean b := by
    unfold Certificate.mean
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [← mul_add, max_add_min, mul_add]
  have h3 := (K.hasInt_q hx').mono ((hmax.mul (3 / 4)).add (hmin.mul (1 / 4))) (by linarith)
    fun z _ _ ↦ by
      have h4 := h1 (K.near z)
      have h5 := hab (K.near z)
      have h6 : ∑ j ∈ K.near z, 4 * σ j ≤ 1 := by
        calc _ ≤ ∑ j, 4 * σ j := Finset.sum_le_univ_sum_of_nonneg fun j ↦ by linarith [hσ j]
          _ = 1 := by rw [← Finset.mul_sum, htot]; norm_num
      have h7 : 0 ≤ min (∑ j ∈ K.near z, 4 * σ j) (1 - ∑ j ∈ K.near z, 4 * σ j) :=
        le_min (Finset.sum_nonneg fun j _ ↦ by linarith [hσ j]) (by linarith)
      linarith
  have h4 := K.mean_top_le
  have h5 := K.zero_le (k := 1 / 1024) (d := 0)
    (p₀ := wt E.mass fun v ↦ min (K.u a v) (K.u b v) ≤ 0) (by norm_num) le_rfl
    (by linarith) hx' hmin (fun z hz ↦ wt_mono E.nonneg fun v hv ↦ by
      simpa only [min_lt_iff, K.u_lt] using hv.trans_lt hz) (E.wt_le_one _)
    fun z _ ↦ by simpa using h2 (K.near z)
  refine ⟨K.o, fun S ↦ ?_⟩
  have h6 := h2 S
  have h7 : (wt E.mass fun v ↦ E.Reach a S v ∨ E.Reach b S v) ≤
      E.p K.o S + wt E.mass fun v ↦ min (K.u a v) (K.u b v) ≤ 0 :=
    wt_le_add E.nonneg fun v hv ↦ by
      by_cases h : E.Reach K.o S v
      · exact .inl h
      · refine .inr (min_le_iff.2 ?_)
        have key {c : C} (hc : E.Reach c S v) : K.u c v ≤ 0 := by
          obtain ⟨j, hj, hcj⟩ := hc
          rw [← K.x_o]
          exact K.u_le (hcj.trans (not_le.1 fun h' ↦ h ⟨j, hj, h'⟩).le)
        exact hv.imp key key
  linarith

/-- Two strong candidates have a common superior. -/
theorem exists_superior (hE : Bad E ε) (hε : 0 < ε) {a b : C} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4)
    (ha : Strong E δ a) (hb : Strong E δ b) :
    ∃ o, (wt E.mass fun v ↦ ¬ (E.rank v o < E.rank v a ∧ E.rank v o < E.rank v b)) ≤
      8192 * (δ + ε) := by
  obtain ⟨K, hK⟩ := hE a b
  obtain ⟨B, hB, hx, -⟩ := K.exists_bound
  have hx' (i : C) : K.x i ≤ B + 3 := by linarith [hx i]
  have hF := ((K.hasInt_p hx' a).add (K.hasInt_p hx' b)).mul (1 / 2)
  have hF' : HasInt (B + 3) _ (B + 3 - 1 / 2 * (K.mean a + K.mean b)) :=
    ⟨hF.1, hF.2.trans (by ring)⟩
  have h0 {c : C} {z : ℝ} (hz : 0 < z) : (wt E.mass fun v ↦ K.u c v ≤ 0) ≤ E.p c (K.near z) :=
    wt_mono E.nonneg fun v hv ↦ K.u_lt.1 (hv.trans_lt hz)
  have h1 := K.zero_le (k := 1 / 1024) (d := δ)
    (p₀ := 1 / 2 * ((wt E.mass fun v ↦ K.u a v ≤ 0) + wt E.mass fun v ↦ K.u b v ≤ 0))
    (by norm_num) hδ (by linarith) hx' hF' (fun z hz ↦ by linarith [h0 (c := a) hz, h0 (c := b) hz])
    (by linarith [E.wt_le_one fun v ↦ K.u a v ≤ 0, E.wt_le_one fun v ↦ K.u b v ≤ 0])
    fun z _ ↦ by
      by_cases hz : z ≤ 3
      · rw [ite_eq_left hz]
        linarith [ha (K.near z), hb (K.near z)]
      · have h2 {c : C} (hc : Strong E δ c) : E.p c (K.near z) = 1 :=
          E.p_of_mem (K.mem_near.2 ((K.mean_le hδ hδ' hc.le).1.trans_lt (not_le.1 hz)))
        rw [ite_eq_right hz, h2 ha, h2 hb]
        have := min_le_right (E.q (K.near z)) (1 - E.q (K.near z))
        linarith [E.q_le_one (K.near z)]
  refine ⟨K.o, ?_⟩
  have h2 : (wt E.mass fun v ↦ ¬ (E.rank v K.o < E.rank v a ∧ E.rank v K.o < E.rank v b)) ≤
      (wt E.mass fun v ↦ K.u a v ≤ 0) + wt E.mass fun v ↦ K.u b v ≤ 0 :=
    wt_le_add E.nonneg fun v hv ↦ by
      rw [not_and_or, not_lt, not_lt] at hv
      rw [← K.x_o]
      exact hv.imp K.u_le K.u_le
  linarith

end MetricVoting
