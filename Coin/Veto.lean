module

public import Coin.Ballots

/-!
# Veto

All voters remove points from the worst candidate that is left, at a rate equal to their weight.
A candidate that is left at the end is good for everyone who removed points.
-/

@[expose] public section

namespace MetricVoting

variable {C V : Type*} [Fintype V] [DecidableEq C]

/-- Veto for the time T. The points σ' are left, and W' is a set of candidates that survive. -/
theorem partial_veto (rank : V → C → ℕ) (ω : V → ℝ)
    (hω : ∀ v, 0 ≤ ω v) (n : ℕ) : ∀ (W : Finset C), W.card = n → W.Nonempty →
    ∀ (σ : C → ℝ), (∀ j, 0 ≤ σ j) → (∀ j ∉ W, σ j = 0) → ∀ T : ℝ, 0 ≤ T →
    T * ∑ v, ω v ≤ ∑ j ∈ W, σ j →
    ∃ (σ' : C → ℝ) (W' : Finset C), W' ⊆ W ∧ W'.Nonempty ∧ (∀ j, 0 ≤ σ' j) ∧
      (∀ j ∉ W', σ' j = 0) ∧ ∑ j ∈ W, σ' j = ∑ j ∈ W, σ j - T * ∑ v, ω v ∧
      ∀ S : Finset C, ∑ j ∈ S, (σ j - σ' j) ≤
        T * wt ω fun v ↦ ∃ j ∈ S, ∀ c ∈ W', rank v c ≤ rank v j := by
  classical
  induction n with
  | zero => intro W hW hne; simp_all
  | succ n ih =>
    intro W hW hne σ hσ hσW T hT hm
    choose w hwW hw using fun v ↦ W.exists_max_image (rank v) hne
    let load (j : C) : ℝ := wt ω fun v ↦ w v = j
    have hload (j : C) : 0 ≤ load j := wt_nonneg hω _
    have hloadW (j : C) (hj : j ∉ W) : load j = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ite_eq_right ?_
      rintro rfl
      exact hj (hwW v)
    have hsum (S : Finset C) : ∑ j ∈ S, load j = wt ω fun v ↦ w v ∈ S := by
      simp only [load, wt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      convert Finset.sum_ite_eq S (w v) fun _ ↦ ω v
    have htot : ∑ j ∈ W, load j = ∑ v, ω v := by
      rw [hsum, ← wt_true]
      exact wt_congr fun v ↦ iff_of_true (hwW v) trivial
    have hcov (S : Finset C) (W' : Finset C) (hW' : W' ⊆ W) :
        ∑ j ∈ S, load j ≤ wt ω fun v ↦ ∃ j ∈ S, ∀ c ∈ W', rank v c ≤ rank v j := by
      rw [hsum]
      exact wt_mono hω fun v hv ↦ ⟨w v, hv, fun c hc ↦ hw v c (hW' hc)⟩
    by_cases hall : ∀ j ∈ W, T * load j ≤ σ j
    · refine ⟨fun j ↦ σ j - T * load j, W, subset_rfl, hne, fun j ↦ ?_, fun j hj ↦ ?_, ?_,
        fun S ↦ ?_⟩
      · by_cases hj : j ∈ W
        · exact sub_nonneg.2 (hall j hj)
        · simp [hσW j hj, hloadW j hj]
      · simp [hσW j hj, hloadW j hj]
      · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htot]
      · simp only [sub_sub_cancel]
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hcov S W subset_rfl) hT
    · push Not at hall
      obtain ⟨j₁, hj₁, hlt⟩ := hall
      have hpos : 0 < load j₁ := by
        rcases (hload j₁).lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at hlt
          exact absurd (hσ j₁) (not_le.2 hlt)
      obtain ⟨j₀, hj₀, hmin⟩ := (W.filter fun j ↦ 0 < load j).exists_min_image
        (fun j ↦ σ j / load j) ⟨j₁, by simp [hj₁, hpos]⟩
      rw [Finset.mem_filter] at hj₀
      set s := σ j₀ / load j₀ with hs
      have hs0 : 0 ≤ s := div_nonneg (hσ _) (hload _)
      have hsT : s < T := by
        refine (hmin j₁ (by simp [hj₁, hpos])).trans_lt ?_
        rwa [div_lt_iff₀ hpos]
      have hle (j : C) : s * load j ≤ σ j := by
        rcases (hload j).lt_or_eq with h | h
        · rw [← le_div_iff₀ h]
          refine hmin j (Finset.mem_filter.2 ⟨?_, h⟩)
          by_contra hj
          exact h.ne' (hloadW j hj)
        · rw [← h, mul_zero]; exact hσ j
      have hzero : σ j₀ - s * load j₀ = 0 := by
        rw [hs, div_mul_cancel₀ _ hj₀.2.ne', sub_self]
      let σ₁ (j : C) : ℝ := σ j - s * load j
      have hωpos : 0 < ∑ v, ω v := by
        rw [← htot]
        exact Finset.sum_pos' (fun j _ ↦ hload j) ⟨j₀, hj₀.1, hj₀.2⟩
      have hσ₁ : ∑ j ∈ W.erase j₀, σ₁ j = ∑ j ∈ W, σ j - s * ∑ v, ω v := by
        rw [Finset.sum_erase (f := σ₁) _ hzero]
        simp only [σ₁]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htot]
      have hrest : (T - s) * ∑ v, ω v ≤ ∑ j ∈ W.erase j₀, σ₁ j := by
        rw [hσ₁]; linarith
      have hne' : (W.erase j₀).Nonempty := by
        by_contra hc
        rw [Finset.not_nonempty_iff_eq_empty] at hc
        rw [hc, Finset.sum_empty] at hrest
        exact absurd hrest (not_le.2 (mul_pos (sub_pos.2 hsT) hωpos))
      obtain ⟨σ', W', hsub, hneW, h0, hz, htotal, hS⟩ := ih (W.erase j₀)
        (by rw [Finset.card_erase_of_mem hj₀.1, hW]; rfl) hne' σ₁ (fun j ↦ sub_nonneg.2 (hle j))
        (fun j hj ↦ by
          by_cases h : j = j₀
          · rw [h]; exact hzero
          · have : j ∉ W := fun h' ↦ hj (Finset.mem_erase.2 ⟨h, h'⟩)
            simp [σ₁, hσW j this, hloadW j this]) (T - s) (sub_nonneg.2 hsT.le) hrest
      refine ⟨σ', W', hsub.trans (Finset.erase_subset _ _), hneW, h0, hz, ?_, fun S ↦ ?_⟩
      · rw [← Finset.sum_erase (a := j₀) W (hz j₀ fun h ↦ (Finset.mem_erase.1 (hsub h)).1 rfl),
          htotal, hσ₁]
        ring
      · calc ∑ j ∈ S, (σ j - σ' j) = s * ∑ j ∈ S, load j + ∑ j ∈ S, (σ₁ j - σ' j) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by simp only [σ₁]; ring
          _ ≤ s * _ + (T - s) * _ := add_le_add
              (mul_le_mul_of_nonneg_left (hcov S W' (hsub.trans (Finset.erase_subset _ _))) hs0)
              (hS S)
          _ = _ := by ring

/-- The winner c of veto: all points in K come from voters who like c at least as much as some
member of K. -/
theorem veto (rank : V → C → ℕ) (ω : V → ℝ)
    (hω : ∀ v, 0 ≤ ω v) (W : Finset C) (hW : W.Nonempty) (σ : C → ℝ) (hσ : ∀ j, 0 ≤ σ j)
    (hσW : ∀ j ∉ W, σ j = 0) (hm : ∑ v, ω v = ∑ j ∈ W, σ j) :
    ∃ c ∈ W, ∀ K : Finset C, ∑ j ∈ K, σ j ≤ wt ω fun v ↦ ∃ j ∈ K, rank v c ≤ rank v j := by
  obtain ⟨σ', W', hsub, ⟨c, hc⟩, h0, hz, htot, hS⟩ :=
    partial_veto rank ω hω _ W rfl hW σ hσ hσW 1 zero_le_one (by rw [one_mul, hm])
  rw [one_mul, hm, sub_self] at htot
  have hσ' (j : C) : σ' j = 0 := by
    by_cases hj : j ∈ W
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ h0 j).1 htot j hj
    · exact hz j fun h ↦ hj (hsub h)
  refine ⟨c, hsub hc, fun K ↦ ?_⟩
  have := hS K
  simp only [hσ', sub_zero, one_mul] at this
  exact this.trans (wt_mono hω fun v ⟨j, hj, h⟩ ↦ ⟨j, hj, h c hc⟩)

end MetricVoting
