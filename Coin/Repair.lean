module

public import Coin.Strong

/-!
# Repair

If a strong candidate rarely reaches a set S, then some candidate near S satisfies the
inequalities of a strong candidate again, up to an error that we can control.
-/

@[expose] public section

namespace MetricVoting

variable {C V : Type*} [Fintype V] {E : Ballots C V} {δ : ℝ}

/-- Candidate c reaches small sets often enough, and large sets up to an error D. -/
structure HasBound (E : Ballots C V) (D : ℝ) (c : C) : Prop where
  nonneg : 0 ≤ D
  small : ∀ K : Finset C, E.q K ≤ 1 / 8 → (1 + 1 / 16384) * E.q K ≤ E.p c K
  large : ∀ K : Finset C, 7 / 8 ≤ E.q K → E.q K - 1 / 2048 * (1 - E.q K) - D ≤ E.p c K

theorem HasBound.mono {D D' : ℝ} {c : C} (h : HasBound E D c) (hD : D ≤ D') : HasBound E D' c :=
  ⟨h.nonneg.trans hD, h.small, fun K hK ↦ by linarith [h.large K hK]⟩

variable [DecidableEq C]

/-- Scores on W proportional to the first places, with a given sum. -/
theorem exists_scores (E : Ballots C V) {W : Finset C} (hW : W.Nonempty) {M : ℝ} (hM : 0 ≤ M) :
    ∃ σ : C → ℝ, (∀ j, 0 ≤ σ j) ∧ (∀ j ∉ W, σ j = 0) ∧ ∑ j ∈ W, σ j = M ∧
      ∀ K : Finset C, (∑ j ∈ K, σ j) * E.q W = M * E.q (K ∩ W) := by
  rcases (E.q_nonneg W).lt_or_eq with h | h
  · refine ⟨fun j ↦ if j ∈ W then M / E.q W * E.score j else 0, fun j ↦ ?_, fun j hj ↦ by simp [hj],
      ?_, fun K ↦ ?_⟩
    · dsimp only
      split_ifs
      · exact mul_nonneg (div_nonneg hM h.le) (E.score_nonneg j)
      · exact le_rfl
    · rw [Finset.sum_ite_mem, Finset.inter_self, ← Finset.mul_sum, ← E.q_eq_sum]
      field_simp
    · rw [Finset.sum_ite_mem, ← Finset.mul_sum, ← E.q_eq_sum]
      field_simp
  · obtain ⟨c, hc⟩ := hW
    refine ⟨fun j ↦ if j = c then M else 0, fun j ↦ ?_, fun j hj ↦ ?_, by simp [hc], fun K ↦ ?_⟩
    · dsimp only
      split_ifs <;> simp [hM]
    · simp [show j ≠ c from fun h ↦ hj (by rwa [h])]
    · have := E.q_mono (Finset.inter_subset_right : K ∩ W ⊆ W)
      rw [← h] at this
      rw [← h, le_antisymm this (E.q_nonneg _)]
      simp

variable [Fintype C]

theorem repair {e : C} (he : Strong E δ e) (hδ : 0 ≤ δ) {S : Finset C} (hS : S.Nonempty)
    (hb : E.p e S + δ ≤ 1 / 65536) :
    ∃ (J : Finset C) (c : C),
      HasBound E (E.p e S - (1 + 1 / 16384) * E.q S - 1 / 16384 * E.q J + 2 * δ) c ∧
      E.q J ≤ 2048 * (E.p e S + δ) ∧ wt E.mass (fun v ↦ ¬ E.Reach c S v) ≤ 8192 * E.q J := by
  classical
  let G (K : Finset C) (v : V) : Prop := ∃ j ∈ K, ∀ i ∈ S, E.rank v i ≤ E.rank v j
  let ν (v : V) : ℝ := if E.Reach e S v then 1 / 4096 * E.mass v else E.mass v
  let lam (v : V) : ℝ := if E.Reach e S v then 4095 / 4096 * E.mass v else 0
  have hν (v : V) : 0 ≤ ν v := by
    have := E.nonneg v
    simp only [ν]; split_ifs <;> linarith
  have hlam (v : V) : 0 ≤ lam v := by
    have := E.nonneg v
    simp only [lam]; split_ifs <;> linarith
  have hadd (v : V) : ν v + lam v = E.mass v := by
    simp only [ν, lam]; split_ifs <;> ring
  have hlamsum : ∑ v, lam v = 4095 / 4096 * E.p e S := by
    simp only [lam, Ballots.p, wt, Finset.mul_sum, mul_ite, mul_zero]
  have hνsum : ∑ v, ν v = 1 - 4095 / 4096 * E.p e S := by
    rw [← hlamsum, eq_sub_iff_add_eq, ← Finset.sum_add_distrib, ← E.total]
    exact Finset.sum_congr rfl fun v _ ↦ hadd v
  let m (K : Finset C) : ℝ := wt ν (G K)
  have hm (K : Finset C) : E.p e (S ∪ K) ≤ E.p e S + m K := by
    calc _ ≤ wt E.mass (E.Reach e S) + wt E.mass fun v ↦ G K v ∧ ¬ E.Reach e S v :=
          wt_le_add E.nonneg fun v ⟨j, hj, hv⟩ ↦ by
            by_cases h : E.Reach e S v
            · exact .inl h
            · refine .inr ⟨⟨j, ?_, fun i hi ↦ ?_⟩, h⟩
              · exact (Finset.mem_union.1 hj).resolve_left fun h' ↦ h ⟨j, h', hv⟩
              · exact (not_le.1 fun h' ↦ h ⟨i, hi, h'⟩).le.trans hv
      _ ≤ _ := add_le_add le_rfl <|
          (wt_le_wt fun v hv ↦ by simp [ν, hv.2]).trans (wt_mono hν fun v hv ↦ hv.1)
  -- the set J
  obtain ⟨J, hJ, hmin⟩ := ((Finset.univ \ S).powerset.filter fun J ↦ E.q J ≤ 1 / 4).exists_min_image
    (fun J ↦ m J - (1 + 1 / 8192) * E.q J) ⟨∅, by simp [Ballots.q, wt]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hJ hmin
  have hdisj : Disjoint S J := Finset.disjoint_left.2 fun i hi hi' ↦ by
    simpa [hi] using hJ.1 hi'
  have hmJ : m J ≤ (1 + 1 / 8192) * E.q J := by
    have := hmin ∅ (by simp [Ballots.q, wt])
    simp only [m, G, Ballots.q, wt, Finset.notMem_empty, false_and, exists_false, ite_false,
      Finset.sum_const_zero] at this ⊢
    linarith
  have hmJ0 : 0 ≤ m J := wt_nonneg hν _
  have hqW : E.q (S ∪ J) = E.q S + E.q J := E.q_union hdisj
  have hqS := E.q_nonneg S
  have hqJ := E.q_nonneg J
  have hb0 := E.p_nonneg e S
  set b := E.p e S with hbdef
  have h24 : (1 + 1 / 1024) * E.q S + (1 / 1024 - 1 / 8192) * E.q J ≤ b + δ ∧
      (1 + 1 / 1024) * (E.q S + E.q J) ≤ b + δ + m J := by
    have h1 := he (S ∪ J)
    have h2 := he.le S
    rw [hqW, min_eq_left (by linarith)] at h1
    have h3 := hm J
    constructor <;> linarith
  have hJsmall : E.q J ≤ 1 / 32 := by linarith
  let m₀ : ℝ := m J + 4095 / 4096 * b
  have hm₀ : m₀ ≤ 5 / 64 := by simp only [m₀]; linarith
  have hm₀0 : 0 ≤ m₀ := by simp only [m₀]; linarith
  let F : ℝ := max 0 ((1 + 1 / 8192) * (E.q S + E.q J) - m₀)
  have hF0 : 0 ≤ F := le_max_left _ _
  have hF1 : (1 + 1 / 8192) * (E.q S + E.q J) - m₀ ≤ F := le_max_right _ _
  have hF : F ≤ b + δ := max_le (by linarith) (by simp only [m₀]; linarith)
  let s₀ : ℝ := F / (1 - m₀)
  have hs0 : 0 ≤ s₀ := div_nonneg hF0 (by linarith)
  have hsF : s₀ * (1 - m₀) = F := div_mul_cancel₀ _ (by linarith)
  have hs1 : s₀ ≤ 1 / 32768 := (div_le_iff₀ (by linarith)).2 (by linarith)
  -- the veto
  let ω (v : V) : ℝ := if G J v then E.mass v else lam v + s₀ * ν v
  have hω (v : V) : 0 ≤ ω v := by
    simp only [ω]; split_ifs
    · exact E.nonneg v
    · exact add_nonneg (hlam v) (mul_nonneg hs0 (hν v))
  have hωsum : ∑ v, ω v = m₀ + F := by
    have h1 : ∑ v, ω v = ∑ v, lam v + (s₀ * ∑ v, ν v + (1 - s₀) * m J) := by
      simp only [m, wt, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have := hadd v
      simp only [ω]; split_ifs
      · linarith
      · ring
    rw [h1, hlamsum, hνsum, ← hsF]
    simp only [m₀]; ring
  have hWne : (S ∪ J).Nonempty := hS.mono Finset.subset_union_left
  obtain ⟨σ, hσ0, hσW, hσsum, hσ⟩ := exists_scores E hWne (M := m₀ + F) (by linarith)
  obtain ⟨c, hc, hcK⟩ := veto E.rank ω hω (S ∪ J) hWne σ hσ0 hσW (by rw [hωsum, hσsum])
  have hreach {v : V} (hv : ¬ G J v) : E.Reach c S v := by
    rcases Finset.mem_union.1 hc with h | h
    · exact ⟨c, h, le_rfl⟩
    · by_contra h'
      exact hv ⟨c, h, fun i hi ↦ (not_le.1 fun h'' ↦ h' ⟨i, hi, h''⟩).le⟩
  -- the main estimate
  have h28 (K : Finset C) :
      (1 - s₀) * (m (J ∪ K \ (S ∪ J)) - m J) + ∑ j ∈ K, σ j ≤ E.p c K := by
    have h1 : E.p c K = wt ω (E.Reach c K) +
        wt (fun v ↦ (1 - s₀) * if G J v then 0 else ν v) (E.Reach c K) := by
      rw [← wt_add]
      refine congrArg (fun f ↦ wt f _) (funext fun v ↦ ?_)
      have := hadd v
      simp only [ω]; split_ifs
      · ring
      · linarith
    have h2 : m (J ∪ K \ (S ∪ J)) ≤ m J + wt (fun v ↦ if G J v then 0 else ν v) (E.Reach c K) := by
      refine (wt_le_add hν (B := G J) (D := fun v ↦ E.Reach c K v ∧ ¬ G J v) ?_).trans
        (add_le_add le_rfl ?_)
      · rintro v ⟨j, hj, hv⟩
        by_cases h : G J v
        · exact .inl h
        · obtain ⟨i, hi, hci⟩ := hreach h
          refine .inr ⟨⟨j, ?_, hci.trans (hv i hi)⟩, h⟩
          exact (Finset.mem_sdiff.1 ((Finset.mem_union.1 hj).resolve_left fun h' ↦
            h ⟨j, h', hv⟩)).1
      · refine (wt_le_wt (ω' := fun v ↦ if G J v then 0 else ν v) fun v hv ↦ ?_).trans
          (wt_mono (fun v ↦ ?_) fun v hv ↦ hv.1)
        · simp [hv.2]
        · split_ifs <;> simp [hν]
    rw [h1, wt_mul]
    have h3 := hcK K
    have h4 : (1 - s₀) * (m (J ∪ K \ (S ∪ J)) - m J) ≤
        (1 - s₀) * wt (fun v ↦ if G J v then 0 else ν v) (E.Reach c K) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h5 : (∑ j ∈ K, σ j) ≤ wt ω (E.Reach c K) := h3
    linarith
  have hsplit (K : Finset C) : E.q K = E.q (K \ (S ∪ J)) + E.q (K ∩ (S ∪ J)) := by
    rw [← E.q_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hσ0' (K : Finset C) : 0 ≤ ∑ j ∈ K, σ j := Finset.sum_nonneg fun j _ ↦ hσ0 j
  have hσq (K : Finset C) : (1 + 1 / 8192) * E.q (K ∩ (S ∪ J)) ≤ ∑ j ∈ K, σ j := by
    have h1 := hσ K
    have h2 := E.q_nonneg (K ∩ (S ∪ J))
    have h3 := E.q_mono (Finset.inter_subset_right : K ∩ (S ∪ J) ⊆ S ∪ J)
    rcases (E.q_nonneg (S ∪ J)).lt_or_eq with h | h
    · refine le_of_mul_le_mul_right ?_ h
      rw [h1]
      rw [hqW] at h ⊢
      nlinarith
    · rw [← h] at h3
      linarith [hσ0' K]
  refine ⟨J, c, ⟨by linarith, fun K hK ↦ ?_, fun K hK ↦ ?_⟩, by linarith, ?_⟩
  · -- small sets
    have hdJ : Disjoint J (K \ (S ∪ J)) := Finset.disjoint_left.2 fun i hi hi' ↦ by
      simp [hi] at hi'
    have h1 := hsplit K
    have h2 := E.q_nonneg (K \ (S ∪ J))
    have h3 := E.q_nonneg (K ∩ (S ∪ J))
    have h4 := hmin (J ∪ K \ (S ∪ J)) ⟨Finset.union_subset hJ.1 fun i hi ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2.1, by rw [E.q_union hdJ]; linarith⟩
    rw [E.q_union hdJ] at h4
    have h5 := h28 K
    have h6 := hσq K
    have h7 : (1 - s₀) * ((1 + 1 / 8192) * E.q (K \ (S ∪ J))) ≤
        (1 - s₀) * (m (J ∪ K \ (S ∪ J)) - m J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  · -- large sets
    have h1 := hsplit K
    have h2 := h28 K
    have h3 := hm (J ∪ K \ (S ∪ J))
    have e1 : S ∪ (J ∪ K \ (S ∪ J)) = K ∪ (S ∪ J) \ K := by
      ext i; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    have e2 : E.q (K ∪ (S ∪ J) \ K) = E.q K + E.q ((S ∪ J) \ K) :=
      E.q_union Finset.disjoint_sdiff
    have e3 : E.q (S ∪ J) = E.q ((S ∪ J) \ K) + E.q (K ∩ (S ∪ J)) := by
      rw [Finset.inter_comm, ← E.q_union (Finset.disjoint_sdiff_inter _ _),
        Finset.sdiff_union_inter]
    have h4 := he (K ∪ (S ∪ J) \ K)
    have h5 := E.q_le_one (K ∪ (S ∪ J) \ K)
    have hy := E.q_nonneg ((S ∪ J) \ K)
    have hx := E.q_nonneg (K ∩ (S ∪ J))
    rw [e1] at h3
    rw [e2] at h4 h5
    rw [min_eq_right (by linarith)] at h4
    have h6 : m (J ∪ K \ (S ∪ J)) ≤ 1 - 4095 / 4096 * b := by
      rw [← hνsum, ← wt_true]
      exact wt_mono hν fun _ _ ↦ trivial
    have h7 : s₀ * (m (J ∪ K \ (S ∪ J)) - m J) ≤ F := by
      rw [← hsF]
      exact mul_le_mul_of_nonneg_left (by simp only [m₀]; linarith) hs0
    rw [hqW] at e3
    -- the bracket
    have h8 : (1 + 1 / 16384) * E.q S + 1 / 16384 * E.q J - δ ≤
        (1 + 1 / 2048) * E.q ((S ∪ J) \ K) + ∑ j ∈ K, σ j - m J - F := by
      have h9 := hσ K
      rw [hqW] at h9
      rcases le_total ((1 + 1 / 8192) * (E.q S + E.q J) - m₀) 0 with hF' | hF'
      · have hFe : F = 0 := max_eq_left hF'
        rw [hFe] at h9 ⊢
        rcases (add_nonneg hqS hqJ).lt_or_eq with h | h
        · have h10 : ∑ j ∈ K, σ j = m₀ * (E.q (K ∩ (S ∪ J)) / (E.q S + E.q J)) := by
            field_simp
            linarith
          have h11 : E.q ((S ∪ J) \ K) =
              (1 - E.q (K ∩ (S ∪ J)) / (E.q S + E.q J)) * (E.q S + E.q J) := by
            field_simp
            linarith
          have h12 : 0 ≤ E.q (K ∩ (S ∪ J)) / (E.q S + E.q J) := by positivity
          have h13 : E.q (K ∩ (S ∪ J)) / (E.q S + E.q J) ≤ 1 := (div_le_one h).2 (by linarith)
          rw [h10, h11]
          generalize E.q (K ∩ (S ∪ J)) / (E.q S + E.q J) = θ at *
          have h14 := mul_nonneg (sub_nonneg.2 h13) (show 0 ≤ (1 + 1 / 2048) * (E.q S + E.q J) -
            m J - ((1 + 1 / 16384) * E.q S + 1 / 16384 * E.q J - δ) by linarith)
          have h15 := mul_nonneg h12 (show 0 ≤ m₀ -
            m J - ((1 + 1 / 16384) * E.q S + 1 / 16384 * E.q J - δ) by simp only [m₀]; linarith)
          linarith
        · have := hσ0' K
          have hS0 : E.q S = 0 := by linarith
          have hJ0 : E.q J = 0 := by linarith
          rw [hS0, hJ0] at *
          linarith
      · have hFe : F = (1 + 1 / 8192) * (E.q S + E.q J) - m₀ := max_eq_right hF'
        have h10 := hσq K
        rw [hFe]
        simp only [m₀]
        linarith
    linarith
  · -- voters for whom c is below S
    calc _ ≤ wt E.mass (G J) := wt_mono E.nonneg fun v hv ↦ by
          by_contra h
          exact hv (hreach h)
      _ ≤ wt (fun v ↦ 4096 * ν v) (G J) := wt_le_wt fun v _ ↦ by
          have := E.nonneg v
          simp only [ν]; split_ifs <;> linarith
      _ = 4096 * m J := wt_mul _ _
      _ ≤ _ := by linarith

end MetricVoting
