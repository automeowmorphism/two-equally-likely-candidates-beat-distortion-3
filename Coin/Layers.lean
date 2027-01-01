module

public import Coin.Minimax

/-!
# Averages as integrals of shares

The average of a nonnegative quantity is the integral over z of the share of voters where it is at
least z.
-/

@[expose] public section

open MeasureTheory intervalIntegral

namespace MetricVoting

variable {V : Type*} [Fintype V] {ω : V → ℝ}

theorem monotone_below (hω : ∀ v, 0 ≤ ω v) (y : V → ℝ) :
    Monotone fun z ↦ wt ω fun v ↦ y v < z :=
  fun _ _ h ↦ wt_mono hω fun _ hv ↦ hv.trans_le h

theorem antitone_above (hω : ∀ v, 0 ≤ ω v) (y : V → ℝ) :
    Antitone fun z ↦ wt ω fun v ↦ z ≤ y v :=
  fun _ _ h ↦ wt_mono hω fun _ hv ↦ h.trans hv

theorem integrable_below (hω : ∀ v, 0 ≤ ω v) (y : V → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun z ↦ wt ω fun v ↦ y v < z) volume a b :=
  (monotone_below hω y).intervalIntegrable

theorem integrable_above (hω : ∀ v, 0 ≤ ω v) (y : V → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun z ↦ wt ω fun v ↦ z ≤ y v) volume a b :=
  (antitone_above hω y).intervalIntegrable

theorem below_eq (y : V → ℝ) (z : ℝ) :
    (wt ω fun v ↦ y v < z) = ∑ v, ω v - wt ω fun v ↦ z ≤ y v := by
  unfold wt
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : y v < z
  · simp [h, not_le.2 h]
  · simp [h, not_lt.1 h]

theorem integral_above (hω : ∀ v, 0 ≤ ω v) {y : V → ℝ} {B : ℝ} (h0 : ∀ v, 0 ≤ y v)
    (hB : ∀ v, y v ≤ B) : ∫ z in 0..B, (wt ω fun v ↦ z ≤ y v) = ∑ v, ω v * y v := by
  classical
  have h1 (v : V) : IntervalIntegrable (fun z ↦ if z ≤ y v then ω v else 0) volume 0 B := by
    refine Antitone.intervalIntegrable fun a b hab ↦ ?_
    have := hω v
    split_ifs with h1 h2 <;> linarith
  unfold wt
  rw [integral_finsetSum fun v _ ↦ h1 v]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have ha : IntervalIntegrable (fun z ↦ if z ≤ y v then ω v else 0) volume 0 (y v) :=
    (h1 v).mono_set (by
      rw [Set.uIcc_of_le (h0 v), Set.uIcc_of_le ((h0 v).trans (hB v))]
      exact Set.Icc_subset_Icc_right (hB v))
  have hb : IntervalIntegrable (fun z ↦ if z ≤ y v then ω v else 0) volume (y v) B :=
    (h1 v).mono_set (by
      rw [Set.uIcc_of_le (hB v), Set.uIcc_of_le ((h0 v).trans (hB v))]
      exact Set.Icc_subset_Icc_left (h0 v))
  rw [← integral_add_adjacent_intervals ha hb]
  have e1 : ∫ z in 0..y v, (if z ≤ y v then ω v else 0) = ∫ _ in 0..y v, ω v := by
    refine integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le (h0 v)] at hz
    simp [hz.2]
  have e2 : ∫ z in y v..B, (if z ≤ y v then ω v else 0) = ∫ _ in y v..B, 0 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z hz ↦ ?_)
    rw [Set.uIoc_of_le (hB v)] at hz
    simp [hz.1]
  rw [e1, e2]
  simp [mul_comm]

theorem integral_below (hω : ∀ v, 0 ≤ ω v) {y : V → ℝ} {B : ℝ} (h0 : ∀ v, 0 ≤ y v)
    (hB : ∀ v, y v ≤ B) :
    ∫ z in 0..B, (wt ω fun v ↦ y v < z) = (∑ v, ω v) * B - ∑ v, ω v * y v := by
  simp_rw [below_eq]
  rw [integral_sub (by simp) (integrable_above hω y 0 B), integral_above hω h0 hB]
  simp [mul_comm]

/-- If one family of weights has less above every positive level, then its weighted sum is
smaller. -/
theorem sum_le_sum_of_above {W : Type*} [Fintype W] {ν : W → ℝ} (hω : ∀ v, 0 ≤ ω v)
    (hν : ∀ w, 0 ≤ ν w) {y : V → ℝ} {x : W → ℝ} (hy : ∀ v, 0 ≤ y v) (hx : ∀ w, 0 ≤ x w)
    (h : ∀ z > 0, (wt ω fun v ↦ z ≤ y v) ≤ wt ν fun w ↦ z ≤ x w) :
    ∑ v, ω v * y v ≤ ∑ w, ν w * x w := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, (∀ v, y v ≤ B) ∧ (∀ w, x w ≤ B) ∧ 0 ≤ B :=
    ⟨∑ v, y v + ∑ w, x w, fun v ↦ (Finset.single_le_sum (fun v _ ↦ hy v) (Finset.mem_univ v)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun w _ ↦ hx w)),
      fun w ↦ (Finset.single_le_sum (fun w _ ↦ hx w) (Finset.mem_univ w)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun v _ ↦ hy v)),
      add_nonneg (Finset.sum_nonneg fun v _ ↦ hy v) (Finset.sum_nonneg fun w _ ↦ hx w)⟩
  rw [← integral_above hω hy hB.1, ← integral_above hν hx hB.2.1]
  refine integral_mono_on_of_le_Ioo hB.2.2 (integrable_above hω y 0 B) (integrable_above hν x 0 B)
    fun z hz ↦ h z hz.1

end MetricVoting
