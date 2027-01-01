module

public import Coin.Veto
public import Coin.Matching

/-!
# A pair for arbitrary points

Given a probability distribution R on the candidates, two candidates in its support together reach
every set a little more often than its R-share.
-/

@[expose] public section

namespace MetricVoting

variable {C V : Type*} [Fintype C] [Fintype V] [DecidableEq C]

section Above

variable (f : C → ℕ) (R : C → ℝ)

/-- The R-share of the candidates above c. -/
def above (c : C) : ℝ := ∑ j ∈ Finset.univ.filter fun j ↦ f j < f c, R j

variable {f R}

omit [Fintype C] in
theorem above_aux (hf : Function.Injective f) (hR : ∀ j, 0 ≤ R j) {τ : ℝ} (hτ : 0 ≤ τ)
    (T : Finset C) :
    τ ^ 2 / 2 - max 0 (τ - ∑ j ∈ T, R j) ^ 2 / 2 ≤
      ∑ c ∈ T, R c * max 0 (τ - ∑ j ∈ T.filter fun j ↦ f j < f c, R j) := by
  induction T using Finset.induction_on_max_value f with
  | empty =>
    simp only [Finset.sum_empty, sub_zero]
    rcases max_cases 0 τ with h | h <;> rw [h.1]
    · simp [le_antisymm h.2 hτ]
    · linarith
  | insert a s ha hmax ih =>
    have h1 : (insert a s).filter (fun j ↦ f j < f a) = s := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun h ↦ h.1.resolve_left fun h' ↦ by simp [h'] at h, fun h ↦ ⟨.inr h, ?_⟩⟩
      exact lt_of_le_of_ne (hmax j h) fun h' ↦ ha (hf h' ▸ h)
    have h2 : ∑ c ∈ s, R c * max 0 (τ - ∑ j ∈ (insert a s).filter fun j ↦ f j < f c, R j) =
        ∑ c ∈ s, R c * max 0 (τ - ∑ j ∈ s.filter fun j ↦ f j < f c, R j) := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Finset.filter_insert, ite_eq_right (not_lt.2 (hmax c hc))]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, h2]
    set x := ∑ j ∈ s, R j
    have := hR a
    rcases max_cases 0 (τ - x) with h | h <;>
    rcases max_cases 0 (τ - (R a + x)) with h' | h' <;>
    rw [h.1] at ih ⊢ <;> rw [h'.1] <;> nlinarith

theorem sq_le_sum_above (hf : Function.Injective f) (hR : ∀ j, 0 ≤ R j) (h1 : ∑ j, R j = 1)
    {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ 1) : τ ^ 2 / 2 ≤ ∑ c, R c * max 0 (τ - above f R c) := by
  have := above_aux hf hR h0 Finset.univ
  rw [h1, max_eq_left (by linarith)] at this
  simpa [above] using this

omit [Fintype C] [DecidableEq C] in
/-- Going up inside S by a random step gains at least half of S. -/
theorem half_sq_le (hR : ∀ j, 0 ≤ R j) (S : Finset C) :
    (∑ j ∈ S, R j) ^ 2 / 2 ≤ ∑ c ∈ S, R c * ∑ j ∈ S.filter fun j ↦ f c ≤ f j, R j := by
  have e : ∑ c ∈ S, R c * ∑ j ∈ S.filter (fun j ↦ f c ≤ f j), R j =
      ∑ c ∈ S, ∑ j ∈ S, if f c ≤ f j then R c * R j else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  have e' : ∑ c ∈ S, ∑ j ∈ S, (if f c ≤ f j then R c * R j else 0) =
      ∑ c ∈ S, ∑ j ∈ S, if f j ≤ f c then R c * R j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp only [mul_comm]
  have : (∑ j ∈ S, R j) ^ 2 ≤ ∑ c ∈ S, ∑ j ∈ S, (if f c ≤ f j then R c * R j else 0) +
      ∑ c ∈ S, ∑ j ∈ S, if f j ≤ f c then R c * R j else 0 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have := mul_nonneg (hR c) (hR j)
    split_ifs <;> linarith
  rw [e]
  linarith

end Above

variable (E : Ballots C V)

/-- A candidate a of the support that is high on many ballots, together with the share of these
ballots on which it reaches S. -/
theorem exists_high {R : C → ℝ} (hR : ∀ j, 0 ≤ R j) (h1 : ∑ j, R j = 1) :
    ∃ a, 0 < R a ∧ ∀ S : Finset C, (∑ j ∈ S, R j) / 20 ≤
      wt E.mass fun v ↦ above (E.rank v) R a < 1 / 8 ∧ E.Reach a S v := by
  classical
  let F (c : C) : ℝ := ∑ v, E.mass v * max 0 (1 / 8 - above (E.rank v) R c)
  obtain ⟨a, ha, hmax⟩ := (Finset.univ.filter fun c ↦ 0 < R c).exists_max_image F (by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
    have : ∑ j, R j ≤ 0 := Finset.sum_nonpos fun j hj ↦ not_lt.1 (hc hj)
    linarith)
  have ha : 0 < R a := by simpa using ha
  have hmax (c : C) : R c * F c ≤ R c * F a := by
    rcases (hR c).lt_or_eq with h | h
    · exact mul_le_mul_of_nonneg_left (hmax c (by simpa using h)) (hR c)
    · simp [← h]
  have hsumF (S : Finset C) : ∑ c ∈ S, R c * F c =
      ∑ v, E.mass v * ∑ c ∈ S, R c * max 0 (1 / 8 - above (E.rank v) R c) := by
    simp only [F, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  have hF : 1 / 128 ≤ F a := by
    have h2 : (1 : ℝ) / 128 ≤ ∑ c, R c * F c := by
      rw [hsumF]
      calc (1 : ℝ) / 128 = ∑ v, E.mass v * ((1 / 8) ^ 2 / 2) := by
            rw [← Finset.sum_mul, E.total]; norm_num
        _ ≤ _ := Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
            (sq_le_sum_above (E.inj v) hR h1 (by norm_num) (by norm_num)) (E.nonneg v)
    calc _ ≤ _ := h2
      _ ≤ ∑ c, R c * F a := Finset.sum_le_sum fun c _ ↦ hmax c
      _ = F a := by rw [← Finset.sum_mul, h1, one_mul]
  have habove (v : V) (c : C) : 0 ≤ above (E.rank v) R c := Finset.sum_nonneg fun j _ ↦ hR j
  let H (v : V) : Prop := above (E.rank v) R a < 1 / 8
  have hH : 1 / 16 ≤ wt E.mass H := by
    have : F a ≤ wt (fun v ↦ 1 / 8 * E.mass v) H := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have := habove v a
      have := E.nonneg v
      by_cases h : H v
      · rw [ite_eq_left h, max_eq_right (by linarith [show above (E.rank v) R a < 1 / 8 from h])]
        nlinarith
      · rw [ite_eq_right h, max_eq_left (by linarith [not_lt.1 h]), mul_zero]
    rw [wt_mul] at this
    linarith
  refine ⟨a, ha, fun S ↦ ?_⟩
  set s := ∑ j ∈ S, R j with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ hR j
  have hs1 : s ≤ 1 := h1 ▸ Finset.sum_le_univ_sum_of_nonneg hR
  have key : s ^ 2 / 2 * wt E.mass (fun v ↦ H v ∧ ¬ E.Reach a S v) ≤
      s / 8 * wt E.mass fun v ↦ H v ∧ E.Reach a S v := by
    have h3 : ∑ c ∈ S, R c * F c ≤ ∑ c ∈ S, R c * F a := Finset.sum_le_sum fun c _ ↦ hmax c
    have h4 : ∑ c ∈ S, R c * F a =
        ∑ v, E.mass v * ∑ c ∈ S, R c * max 0 (1 / 8 - above (E.rank v) R a) := by
      simp only [F, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hsumF, h4, ← sub_nonneg, ← Finset.sum_sub_distrib] at h3
    rw [← wt_mul, ← wt_mul, ← sub_nonneg]
    refine h3.trans ?_
    unfold wt
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hμ := E.nonneg v
    have hsub (c : C) : R c * max 0 (1 / 8 - above (E.rank v) R a) -
        R c * max 0 (1 / 8 - above (E.rank v) R c) ≤ R c * max 0 (1 / 8 - above (E.rank v) R a) :=
      sub_le_self _ (mul_nonneg (hR c) (le_max_left _ _))
    by_cases hv : H v
    · have hmx : max 0 (1 / 8 - above (E.rank v) R a) = 1 / 8 - above (E.rank v) R a :=
        max_eq_right (by linarith [show above (E.rank v) R a < 1 / 8 from hv])
      by_cases hr : E.Reach a S v
      · simp only [hv, hr, and_true, not_true_eq_false, and_false, ite_true, ite_false, sub_zero]
        rw [mul_comm (s / 8)]
        refine mul_le_mul_of_nonneg_left ?_ hμ
        calc _ ≤ ∑ c ∈ S, R c * (1 / 8) := by
              refine Finset.sum_le_sum fun c _ ↦ (hsub c).trans ?_
              rw [hmx]
              exact mul_le_mul_of_nonneg_left (by linarith [habove v a]) (hR c)
          _ = s / 8 := by rw [← Finset.sum_mul]; ring
      · simp only [hv, hr, and_true, not_false_eq_true, and_false, ite_true, ite_false, zero_sub]
        rw [mul_comm (s ^ 2 / 2), ← mul_neg]
        refine mul_le_mul_of_nonneg_left ?_ hμ
        have hr' : ∀ j ∈ S, E.rank v j < E.rank v a := by
          intro j hj
          by_contra hc
          exact hr ⟨j, hj, not_lt.1 hc⟩
        have hgain (c : C) (hc : c ∈ S) : above (E.rank v) R c +
            ∑ j ∈ S.filter (fun j ↦ E.rank v c ≤ E.rank v j), R j ≤ above (E.rank v) R a := by
          unfold above
          rw [← Finset.sum_union]
          · refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ hR j
            have := hr' c hc
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            rcases hj with hj | hj
            · omega
            · exact hr' j hj.1
          · rw [Finset.disjoint_left]
            intro j hj hj'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
            omega
        calc _ ≤ ∑ c ∈ S, -(R c * ∑ j ∈ S.filter (fun j ↦ E.rank v c ≤ E.rank v j), R j) := by
              refine Finset.sum_le_sum fun c hc ↦ ?_
              rw [hmx, ← mul_sub, ← mul_neg]
              refine mul_le_mul_of_nonneg_left ?_ (hR c)
              linarith [hgain c hc, le_max_right 0 (1 / 8 - above (E.rank v) R c)]
          _ ≤ _ := by
              rw [Finset.sum_neg_distrib]
              exact neg_le_neg (half_sq_le hR S)
    · simp only [hv, false_and, ite_false, sub_zero]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hsub c) hμ).trans ?_
      rw [max_eq_left (by linarith [not_lt.1 (show ¬ above (E.rank v) R a < 1 / 8 from hv)])]
      simp
  have hsplit : wt E.mass H ≤ wt E.mass (fun v ↦ H v ∧ ¬ E.Reach a S v) +
      wt E.mass fun v ↦ H v ∧ E.Reach a S v := wt_le_add E.nonneg fun v hv ↦ by tauto
  change s / 20 ≤ wt E.mass fun v ↦ H v ∧ E.Reach a S v
  rcases hs0.lt_or_eq with h | h
  · have h5 : s / 2 * wt E.mass (fun v ↦ H v ∧ ¬ E.Reach a S v) ≤
        1 / 8 * wt E.mass fun v ↦ H v ∧ E.Reach a S v :=
      le_of_mul_le_mul_left (by linarith) h
    have h6 := wt_nonneg E.nonneg fun v ↦ H v ∧ E.Reach a S v
    nlinarith
  · rw [← h, zero_div]
    exact wt_nonneg E.nonneg _

/-- Lemma 6: a pair for arbitrary points R. -/
theorem exists_pair {R : C → ℝ} (hR : ∀ j, 0 ≤ R j) (h1 : ∑ j, R j = 1) :
    ∃ a b, 0 < R a ∧ 0 < R b ∧ ∀ S : Finset C,
      ∑ j ∈ S, R j + 1 / 128 * min (∑ j ∈ S, R j) (1 - ∑ j ∈ S, R j) ≤
        wt E.mass fun v ↦ E.Reach a S v ∨ E.Reach b S v := by
  classical
  obtain ⟨a, ha, hreach⟩ := exists_high E hR h1
  let H (v : V) : Prop := above (E.rank v) R a < 1 / 8
  let μH (v : V) : ℝ := if H v then E.mass v else 0
  have hμH (v : V) : 0 ≤ μH v := by simp only [μH]; split_ifs <;> simp [E.nonneg]
  have hμH' (v : V) : μH v ≤ E.mass v := by simp only [μH]; split_ifs <;> simp [E.nonneg]
  let G (v : V) (j : C) : Prop := E.rank v a ≤ E.rank v j
  obtain ⟨π₁, h0, hG, hrow, hcol⟩ := exists_matching G μH (fun j ↦ R j / 20) hμH
    (fun j ↦ by linarith [hR j]) (fun S ↦ by
      rw [← Finset.sum_div]
      refine (hreach S).trans (le_of_eq ?_)
      unfold wt
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [μH, H, Ballots.Reach, G]
      by_cases hx : above (E.rank v) R a < 1 / 8 <;>
      by_cases hy : ∃ j ∈ S, E.rank v a ≤ E.rank v j <;> simp only [hx, hy, and_self, and_true,
        and_false, ite_true, ite_false])
  let π₂ (v : V) (j : C) : ℝ := if G v j then μH v * R j else 0
  let π (v : V) (j : C) : ℝ := (π₁ v j + π₂ v j) / 2
  have h0' (v : V) (j : C) : 0 ≤ π₂ v j := by
    simp only [π₂]; split_ifs <;> simp [mul_nonneg, hμH, hR]
  have hπ0 (v : V) (j : C) : 0 ≤ π v j := by
    have := h0 v j; have := h0' v j; simp only [π]; linarith
  have hπG (v : V) (j : C) (h : ¬ G v j) : π v j = 0 := by simp [π, π₂, h, hG v j h]
  have hrow' (v : V) : ∑ j, π v j ≤ E.mass v := by
    have h2 : ∑ j, π₂ v j ≤ μH v := by
      calc _ ≤ ∑ j, μH v * R j := Finset.sum_le_sum fun j _ ↦ by
            simp only [π₂]; split_ifs <;> simp [mul_nonneg, hμH, hR]
        _ = μH v := by rw [← Finset.mul_sum, h1, mul_one]
    have := hrow v; have := hμH' v
    simp only [π]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith
  have hcol' (j : C) : ∑ v, π v j ≤ R j := by
    have h2 : ∑ v, π₂ v j ≤ R j := by
      calc _ ≤ ∑ v, E.mass v * R j := Finset.sum_le_sum fun v _ ↦ by
            have := mul_le_mul_of_nonneg_right (hμH' v) (hR j)
            have := mul_nonneg (E.nonneg v) (hR j)
            simp only [π₂]; split_ifs <;> linarith
        _ = R j := by rw [← Finset.sum_mul, E.total, one_mul]
    have := hcol j; have := hR j
    simp only [π]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith
  obtain ⟨b, hb, hveto⟩ := veto E.rank (fun v ↦ E.mass v - ∑ j, π v j)
    (fun v ↦ sub_nonneg.2 (hrow' v)) (Finset.univ.filter fun j ↦ 0 < R j) ⟨a, by simp [ha]⟩
    (fun j ↦ R j - ∑ v, π v j) (fun j ↦ sub_nonneg.2 (hcol' j)) (fun j hj ↦ by
      have hj : R j = 0 := le_antisymm (by simpa using hj) (hR j)
      have : 0 ≤ ∑ v, π v j := Finset.sum_nonneg fun v _ ↦ hπ0 v j
      have := hcol' j
      linarith) (by
      have hz : ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < R j), (R j - ∑ v, π v j) =
          ∑ j, (R j - ∑ v, π v j) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hj : R j = 0 := le_antisymm (by simpa using hj) (hR j)
        have : 0 ≤ ∑ v, π v j := Finset.sum_nonneg fun v _ ↦ hπ0 v j
        have := hcol' j
        linarith
      rw [hz, Finset.sum_sub_distrib, Finset.sum_sub_distrib, E.total, h1, Finset.sum_comm])
  refine ⟨a, b, ha, by simpa using hb, fun S ↦ ?_⟩
  set s := ∑ j ∈ S, R j with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ hR j
  have hs1 : s ≤ 1 := h1 ▸ Finset.sum_le_univ_sum_of_nonneg hR
  have hcompl : ∑ j ∈ Sᶜ, R j = 1 - s := by
    rw [← h1, ← Finset.sum_add_sum_compl S R]; ring
  let U (v : V) : Prop := E.Reach a S v ∨ E.Reach b S v
  change _ ≤ wt E.mass U
  -- everything outside S that was matched to voters in U is a gain
  have gain : s + wt (fun v ↦ ∑ j ∈ Sᶜ, π v j) U ≤ wt E.mass U := by
    have e1 : wt E.mass U = wt (fun v ↦ E.mass v - ∑ j, π v j) U +
        wt (fun v ↦ ∑ j, π v j) U := by
      rw [← wt_add]; simp
    have e2 : wt (fun v ↦ ∑ j, π v j) U =
        wt (fun v ↦ ∑ j ∈ S, π v j) U + wt (fun v ↦ ∑ j ∈ Sᶜ, π v j) U := by
      rw [← wt_add]; simp only [Finset.sum_add_sum_compl]
    have e3 : wt (fun v ↦ ∑ j ∈ S, π v j) U = ∑ j ∈ S, ∑ v, π v j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with hv
      · rfl
      · refine (Finset.sum_eq_zero fun j hj ↦ hπG v j fun hg ↦ hv (.inl ⟨j, hj, hg⟩)).symm
    have e4 := (hveto S).trans (wt_mono (B := U) (fun v ↦ sub_nonneg.2 (hrow' v))
      fun v hv ↦ .inr hv)
    rw [Finset.sum_sub_distrib] at e4
    linarith
  have hUa (v : V) (h : E.Reach a S v) : U v := .inl h
  suffices 1 / 128 * min s (1 - s) ≤ wt (fun v ↦ ∑ j ∈ Sᶜ, π v j) U by linarith
  rcases le_or_gt s (1 / 2) with hs2 | hs2
  · rw [min_eq_left (by linarith)]
    have h2 : wt (fun v ↦ 3 / 16 * E.mass v) (fun v ↦ H v ∧ E.Reach a S v) ≤
        wt (fun v ↦ ∑ j ∈ Sᶜ, π v j) fun v ↦ H v ∧ E.Reach a S v := by
      refine wt_le_wt fun v hv ↦ ?_
      have h3 : 7 / 8 - s ≤ ∑ j ∈ Sᶜ.filter (G v), R j := by
        have h4 : above (E.rank v) R a + ∑ j ∈ Finset.univ.filter (G v), R j = 1 := by
          rw [← h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j ↦ E.rank v j < E.rank v a) R]
          simp only [above, G, not_lt]
        have h5 : ∑ j ∈ Finset.univ.filter (G v), R j ≤ s + ∑ j ∈ Sᶜ.filter (G v), R j := by
          rw [hs, ← Finset.sum_union (Finset.disjoint_left.2 fun j hj hj' ↦ by
            simp only [Finset.mem_filter, Finset.mem_compl] at hj'; exact hj'.1 hj)]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ hR j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_compl] at hj ⊢
          tauto
        have h6 : above (E.rank v) R a < 1 / 8 := hv.1
        linarith
      have h7 : ∑ j ∈ Sᶜ, π₂ v j = E.mass v * ∑ j ∈ Sᶜ.filter (G v), R j := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hH : μH v = E.mass v := ite_eq_left hv.1
        simp only [π₂, hH]
        split_ifs <;> simp
      have h8 : ∑ j ∈ Sᶜ, π₂ v j / 2 ≤ ∑ j ∈ Sᶜ, π v j :=
        Finset.sum_le_sum fun j _ ↦ by simp only [π]; linarith [h0 v j]
      rw [← Finset.sum_div, h7] at h8
      have := E.nonneg v
      nlinarith
    rw [wt_mul] at h2
    have h9 := wt_mono (B := U) (A := fun v ↦ H v ∧ E.Reach a S v)
      (fun v ↦ Finset.sum_nonneg fun j (_ : j ∈ Sᶜ) ↦ hπ0 v j) fun v hv ↦ hUa v hv.2
    have := hreach S
    change s / 20 ≤ wt E.mass fun v ↦ H v ∧ E.Reach a S v at this
    linarith
  · rw [min_eq_right (by linarith)]
    have h2 : ∑ v, ∑ j ∈ Sᶜ, π₁ v j / 2 ≤ wt (fun v ↦ ∑ j ∈ Sᶜ, π v j) U := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have h3 : ∑ j ∈ Sᶜ, π₁ v j / 2 ≤ ∑ j ∈ Sᶜ, π v j :=
        Finset.sum_le_sum fun j _ ↦ by simp only [π]; linarith [h0' v j]
      by_cases hv : U v
      · rwa [ite_eq_left hv]
      · rw [ite_eq_right hv]
        have hH : ¬ H v := by
          intro hH
          have h4 : above (E.rank v) R a < 1 / 8 := hH
          have h5 : s ≤ above (E.rank v) R a := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ hR j
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hc
            exact hv (.inl ⟨j, hj, not_lt.1 hc⟩)
          linarith
        have h6 := hrow v
        simp only [μH, hH, ite_false] at h6
        have h7 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sᶜ)
          fun j _ _ ↦ h0 v j
        rw [← Finset.sum_div]
        linarith
    rw [Finset.sum_comm] at h2
    simp only [← Finset.sum_div, hcol, hcompl] at h2
    linarith

end MetricVoting
