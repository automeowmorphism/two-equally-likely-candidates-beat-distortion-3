module

public import Coin.Minimax

/-!
# A pair that no candidate beats too often
-/

@[expose] public section

namespace MetricVoting

variable {C V : Type*} [Fintype C] [Fintype V] [DecidableEq C]

/-- The middle of the interval of c, if the candidates are laid out on [0, 1] from worst to best
with lengths β. -/
noncomputable def middle (f : C → ℕ) (β : C → ℝ) (T : Finset C) (c : C) : ℝ :=
  ∑ j ∈ T.filter (fun j ↦ f c < f j), β j + β c / 2

/-- The expected maximum of random points in the intervals of a and b. -/
noncomputable def pairMax (f : C → ℕ) (β : C → ℝ) (T : Finset C) (a b : C) : ℝ :=
  if a = b then middle f β T a + β a / 6 else max (middle f β T a) (middle f β T b)

omit [Fintype C] in
theorem sum_pairMax {f : C → ℕ} (hf : Function.Injective f) {β : C → ℝ} (hβ : ∀ c, 0 ≤ β c)
    (T : Finset C) : ∑ a ∈ T, ∑ b ∈ T, β a * β b * pairMax f β T a b =
      2 / 3 * (∑ c ∈ T, β c) ^ 3 := by
  induction T using Finset.induction_on_min_value f with
  | empty => simp
  | insert a s ha hmin ih =>
    -- a is the best candidate, at the upper end
    have hlt (c : C) (hc : c ∈ s) : f a < f c :=
      lt_of_le_of_ne (hmin c hc) fun h ↦ ha (hf h ▸ hc)
    have h1 : middle f β (insert a s) a = ∑ j ∈ s, β j + β a / 2 := by
      unfold middle
      congr 2
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun h ↦ h.1.resolve_left fun h' ↦ by simp [h'] at h, fun h ↦ ⟨.inr h, hlt j h⟩⟩
    have h2 (c : C) (hc : c ∈ s) : middle f β (insert a s) c = middle f β s c := by
      unfold middle
      rw [Finset.filter_insert, ite_eq_right (not_lt.2 (hlt c hc).le)]
    have h3 (c : C) (hc : c ∈ s) : middle f β (insert a s) c ≤ middle f β (insert a s) a := by
      rw [h1, h2 c hc]
      unfold middle
      have : ∑ j ∈ s.filter (fun j ↦ f c < f j), β j + β c ≤ ∑ j ∈ s, β j := by
        rw [add_comm, ← Finset.sum_insert (by simp)]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ hβ j
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hc
        · exact (Finset.mem_filter.1 hj).1
      linarith [hβ a, hβ c]
    have e1 (c : C) (hc : c ∈ s) : pairMax f β (insert a s) a c = ∑ j ∈ s, β j + β a / 2 := by
      have : a ≠ c := fun h ↦ ha (h ▸ hc)
      rw [pairMax, ite_eq_right this, max_eq_left (h3 c hc), h1]
    have e2 (c : C) (hc : c ∈ s) : pairMax f β (insert a s) c a = ∑ j ∈ s, β j + β a / 2 := by
      have : c ≠ a := fun h ↦ ha (h ▸ hc)
      rw [pairMax, ite_eq_right this, max_eq_right (h3 c hc), h1]
    have e3 : ∑ c ∈ s, ∑ b ∈ s, β c * β b * pairMax f β (insert a s) c b =
        2 / 3 * (∑ c ∈ s, β c) ^ 3 := by
      rw [← ih]
      refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun b hb ↦ ?_
      unfold pairMax
      rw [h2 c hc, h2 b hb]
    have e4 : ∑ b ∈ s, β a * β b * pairMax f β (insert a s) a b =
        β a * (∑ c ∈ s, β c) * (∑ j ∈ s, β j + β a / 2) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b hb ↦ by rw [e1 b hb]
    have e5 : ∑ c ∈ s, β c * β a * pairMax f β (insert a s) c a =
        β a * (∑ c ∈ s, β c) * (∑ j ∈ s, β j + β a / 2) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b hb ↦ by rw [e2 b hb]; ring
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib]
    rw [e3, e4, e5, pairMax, ite_eq_left rfl, h1]
    ring

/-- Lemma 12: some pair is such that no candidate is preferred to both by more than 5/6 of the
voters. -/
theorem exists_undominated_pair [Nonempty C] (E : Ballots C V) :
    ∃ a b, ∀ c, (wt E.mass fun v ↦ E.rank v c < E.rank v a ∧ E.rank v c < E.rank v b) ≤ 5 / 6 := by
  classical
  -- an optimal strategy in the majority game
  let M (c j : C) : ℝ := if c = j then 1 / 2 else E.rho j c
  have hM (c j : C) : M c j + M j c = 1 := by
    by_cases h : c = j
    · subst h; norm_num [M]
    · simp only [M, h, Ne.symm h, ite_false]
      refine le_antisymm ?_ (E.one_le_add fun v ↦ ?_)
      · calc _ ≤ wt E.mass fun _ ↦ True := add_wt_le E.nonneg (fun _ _ ↦ trivial)
              (fun _ _ ↦ trivial) fun v h1 h2 ↦ by omega
          _ = 1 := by rw [wt_true, E.total]
      · have : E.rank v c ≠ E.rank v j := fun h' ↦ h (E.inj v h')
        exact (lt_or_gt_of_ne this)
  obtain ⟨β, ⟨hβ0, hβ1⟩, hβ⟩ := minimax (fun j c ↦ M j c) (1 / 2) (by
    rintro y ⟨hy0, hy1⟩
    by_contra hc
    push Not at hc
    have h1 : ∑ a, y a * ∑ b, y b * M a b < 1 / 2 := by
      obtain ⟨a, -, ha⟩ : ∃ a ∈ Finset.univ, 0 < y a := by
        by_contra h
        push Not at h
        linarith [Finset.sum_nonpos h]
      calc _ < ∑ a, y a * (1 / 2) := Finset.sum_lt_sum
              (fun a _ ↦ mul_le_mul_of_nonneg_left (hc a).le (hy0 a))
              ⟨a, Finset.mem_univ a, mul_lt_mul_of_pos_left (hc a) ha⟩
        _ = 1 / 2 := by rw [← Finset.sum_mul, hy1, one_mul]
    have h2 : ∑ a, y a * ∑ b, y b * M a b = ∑ a, y a * ∑ b, y b * M b a := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have h3 : ∑ a, y a * ∑ b, y b * M a b + ∑ a, y a * ∑ b, y b * M b a = 1 := by
      rw [← Finset.sum_add_distrib]
      simp only [← mul_add, ← Finset.sum_add_distrib, hM, mul_one, hy1]
    linarith)
  let m (v : V) (c : C) : ℝ := middle (E.rank v) β Finset.univ c
  let w (v : V) (a b : C) : ℝ := pairMax (E.rank v) β Finset.univ a b
  -- the average middle of a candidate is at most 1/2
  have hm (c : C) : ∑ v, E.mass v * m v c ≤ 1 / 2 := by
    have h1 : ∑ v, E.mass v * m v c = ∑ j, β j * M c j := by
      have h2 (v : V) : m v c = ∑ j, β j * if c = j then 1 / 2 else
          if E.rank v c < E.rank v j then 1 else 0 := by
        simp only [m, middle]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), add_comm]
        congr 1
        · simp; ring
        · rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
          simp only [lt_self_iff_false, ite_false, zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [(Finset.ne_of_mem_erase hj).symm]
      simp only [h2, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : c = j
      · simp only [M, hj, ite_true]
        rw [← Finset.sum_mul, E.total, one_mul]
      · simp only [M, hj, ite_false, Ballots.rho, wt, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> simp [mul_comm]
    have h2 : ∑ j, β j * M c j + ∑ j, β j * M j c = 1 := by
      rw [← Finset.sum_add_distrib]
      simp only [← mul_add, hM, mul_one, hβ1]
    linarith [hβ c]
  obtain ⟨a, b, hab⟩ : ∃ a b, 2 / 3 ≤ ∑ v, E.mass v * w v a b := by
    by_contra hc
    push Not at hc
    have h1 : ∑ a, ∑ b, β a * β b * ∑ v, E.mass v * w v a b = 2 / 3 := by
      have h2 (v : V) : ∑ a, ∑ b, β a * β b * w v a b = 2 / 3 := by
        rw [sum_pairMax (E.inj v) hβ0, hβ1]; norm_num
      calc _ = ∑ v, E.mass v * ∑ a, ∑ b, β a * β b * w v a b := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm (s := (Finset.univ : Finset V))]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm (s := (Finset.univ : Finset V))]
            exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
        _ = 2 / 3 := by simp only [h2, ← Finset.sum_mul, E.total, one_mul]
    obtain ⟨a, -, ha⟩ : ∃ a ∈ Finset.univ, 0 < β a := by
      by_contra h
      push Not at h
      linarith [Finset.sum_nonpos h]
    have h3 : ∑ a, ∑ b, β a * β b * ∑ v, E.mass v * w v a b < ∑ a, ∑ b, β a * β b * (2 / 3) := by
      refine Finset.sum_lt_sum (fun a _ ↦ Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (hc a b).le (mul_nonneg (hβ0 a) (hβ0 b)))
        ⟨a, Finset.mem_univ a, Finset.sum_lt_sum (fun b _ ↦
        mul_le_mul_of_nonneg_left (hc a b).le (mul_nonneg (hβ0 a) (hβ0 b)))
        ⟨a, Finset.mem_univ a, mul_lt_mul_of_pos_left (hc a a) (mul_pos ha ha)⟩⟩
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hβ1] at h3
    linarith
  have hhigh (v : V) (c : C) : 0 ≤ m v c ∧ m v c + β c / 2 ≤ 1 := by
    simp only [m, middle]
    refine ⟨add_nonneg (Finset.sum_nonneg fun j _ ↦ hβ0 j) (by linarith [hβ0 c]), ?_⟩
    rw [add_assoc, add_halves, add_comm, ← Finset.sum_insert (by simp), ← hβ1]
    exact Finset.sum_le_univ_sum_of_nonneg hβ0
  have hstep (v : V) (c d : C) (h : E.rank v c < E.rank v d) : m v d + β d / 2 ≤ m v c := by
    simp only [m, middle]
    rw [add_assoc, add_halves, add_comm, ← Finset.sum_insert (by simp)]
    have : ∑ j ∈ insert d (Finset.univ.filter fun j ↦ E.rank v d < E.rank v j), β j ≤
        ∑ j ∈ Finset.univ.filter fun j ↦ E.rank v c < E.rank v j, β j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ hβ0 j
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with rfl | hj <;> omega
    linarith [hβ0 c]
  refine ⟨a, b, fun c ↦ ?_⟩
  have key : ∑ v, E.mass v * w v a b ≤ ∑ v, E.mass v * m v c +
      (1 - wt E.mass fun v ↦ E.rank v c < E.rank v a ∧ E.rank v c < E.rank v b) := by
    rw [← E.total]
    unfold wt
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hμ := E.nonneg v
    have hle1 : w v a b ≤ 1 := by
      have h1 := hhigh v a; have h2 := hhigh v b; have := hβ0 a; have := hβ0 b
      simp only [w, pairMax]
      split_ifs
      · linarith [show m v a = middle (E.rank v) β Finset.univ a from rfl]
      · exact max_le (by linarith [show m v a = middle (E.rank v) β Finset.univ a from rfl])
          (by linarith [show m v b = middle (E.rank v) β Finset.univ b from rfl])
    split_ifs with h
    · have h1 := hstep v c a h.1; have h2 := hstep v c b h.2; have := hβ0 a; have := hβ0 b
      have : w v a b ≤ m v c := by
        simp only [w, pairMax]
        split_ifs
        · linarith [show m v a = middle (E.rank v) β Finset.univ a from rfl]
        · exact max_le (by linarith [show m v a = middle (E.rank v) β Finset.univ a from rfl])
            (by linarith [show m v b = middle (E.rank v) β Finset.univ b from rfl])
      nlinarith
    · have := (hhigh v c).1
      nlinarith
  linarith [hm c]

end MetricVoting
