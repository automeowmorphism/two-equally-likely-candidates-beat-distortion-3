module

public import Coin.Layers

/-!
# Matchings with real weights
-/

@[expose] public section

namespace MetricVoting

variable {C V : Type*} [Fintype C] [Fintype V]

/-- Hall's theorem with weights: demands d and capacities m, along the edges G. -/
theorem exists_matching (G : V → C → Prop) (m : V → ℝ) (d : C → ℝ) (hm : ∀ v, 0 ≤ m v)
    (hd : ∀ j, 0 ≤ d j) (h : ∀ S : Finset C, ∑ j ∈ S, d j ≤ wt m fun v ↦ ∃ j ∈ S, G v j) :
    ∃ π : V → C → ℝ, (∀ v j, 0 ≤ π v j) ∧ (∀ v j, ¬ G v j → π v j = 0) ∧
      (∀ v, ∑ j, π v j ≤ m v) ∧ ∀ j, ∑ v, π v j = d j := by
  classical
  rcases isEmpty_or_nonempty C with hC | hC
  · exact ⟨fun _ _ ↦ 0, by simp, by simp, by simpa using hm, by simp⟩
  -- a pure strategy sends every voter to one candidate
  let M (φ : V → C) (j : C) : ℝ := ∑ v, (if φ v = j ∧ G v j then m v else 0) - d j
  obtain ⟨x, ⟨hx0, hx1⟩, hx⟩ := minimax M 0 (by
    rintro y ⟨hy0, -⟩
    have best (v : V) : ∃ j, (∀ i, G v i → G v j ∧ y i ≤ y j) := by
      by_cases hv : ∃ i, G v i
      · obtain ⟨i, hi⟩ := hv
        obtain ⟨j, hj, hj'⟩ := (Finset.univ.filter (G v)).exists_max_image y ⟨i, by simp [hi]⟩
        exact ⟨j, fun i hi ↦ ⟨by simpa using hj, hj' i (by simp [hi])⟩⟩
      · exact ⟨Classical.arbitrary C, fun i hi ↦ absurd ⟨i, hi⟩ hv⟩
    choose φ hφ using best
    refine ⟨φ, ?_⟩
    have key : ∑ j, d j * y j ≤ ∑ v, m v * (if G v (φ v) then y (φ v) else 0) := by
      refine sum_le_sum_of_above hd hm hy0 (fun v ↦ by split_ifs <;> simp [hy0]) fun z hz ↦ ?_
      calc (wt d fun j ↦ z ≤ y j) = ∑ j ∈ Finset.univ.filter fun j ↦ z ≤ y j, d j := by
            rw [Finset.sum_filter]; unfold wt; congr!
        _ ≤ _ := h _
        _ ≤ _ := wt_mono hm fun v ⟨j, hj, hv⟩ ↦ by
            obtain ⟨h1, h2⟩ := hφ v j hv
            rw [ite_eq_left h1]
            exact (Finset.mem_filter.1 hj).2.trans h2
    have : ∑ j, y j * M φ j = ∑ v, m v * (if G v (φ v) then y (φ v) else 0) - ∑ j, d j * y j := by
      simp only [M, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_eq_single (φ v) (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
        split_ifs <;> simp_all [mul_comm]
      · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith)
  let π (v : V) (j : C) : ℝ := ∑ φ, x φ * if φ v = j ∧ G v j then m v else 0
  have hπ (v : V) (j : C) : 0 ≤ π v j := Finset.sum_nonneg fun φ _ ↦
    mul_nonneg (hx0 φ) (by split_ifs <;> simp [hm])
  have hrow (v : V) : ∑ j, π v j ≤ m v := by
    simp only [π]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ φ, x φ * m v := by
          refine Finset.sum_le_sum fun φ _ ↦ ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (hx0 φ)
          rw [Finset.sum_eq_single (φ v) (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
          split_ifs <;> simp [hm]
      _ = m v := by rw [← Finset.sum_mul, hx1, one_mul]
  have hcol (j : C) : d j ≤ ∑ v, π v j := by
    have := hx j
    simp only [M, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx1, one_mul] at this
    simp only [π]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    linarith
  -- reduce to exact demands
  have hc (j : C) : 0 ≤ d j / ∑ v, π v j := div_nonneg (hd j) ((hd j).trans (hcol j))
  have hc1 (j : C) : d j / ∑ v, π v j ≤ 1 := div_le_one_of_le₀ (hcol j) ((hd j).trans (hcol j))
  refine ⟨fun v j ↦ d j / (∑ v, π v j) * π v j, fun v j ↦ mul_nonneg (hc j) (hπ v j),
    fun v j hv ↦ by simp [π, hv], fun v ↦ ?_, fun j ↦ ?_⟩
  · exact (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (hπ v j) (hc1 j)).trans (hrow v)
  · rw [← Finset.mul_sum]
    rcases (hd j).lt_or_eq with h0 | h0
    · exact div_mul_cancel₀ _ (h0.trans_le (hcol j)).ne'
    · simp [← h0]

end MetricVoting
