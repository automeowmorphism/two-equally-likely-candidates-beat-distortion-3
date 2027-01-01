module

public import Coin.Ballots
public import Coin.Layers

/-!
# Metric certificates

Fix a consistent metric and a candidate o. What the proof needs from the metric are the
distances from o, scaled so that the mean distance from o to the voters is at most 1.
-/

@[expose] public section

open MeasureTheory

namespace MetricVoting

/-- f is integrable on [0,B] with integral I. -/
def HasInt (B : ℝ) (f : ℝ → ℝ) (I : ℝ) : Prop :=
  IntervalIntegrable f volume 0 B ∧ ∫ z in 0..B, f z = I

namespace HasInt

variable {B I J : ℝ} {f g : ℝ → ℝ}

theorem add (hf : HasInt B f I) (hg : HasInt B g J) : HasInt B (fun z ↦ f z + g z) (I + J) :=
  ⟨hf.1.add hg.1, by rw [intervalIntegral.integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem sub (hf : HasInt B f I) (hg : HasInt B g J) : HasInt B (fun z ↦ f z - g z) (I - J) :=
  ⟨hf.1.sub hg.1, by rw [intervalIntegral.integral_sub hf.1 hg.1, hf.2, hg.2]⟩

theorem mul (c : ℝ) (hf : HasInt B f I) : HasInt B (fun z ↦ c * f z) (c * I) :=
  ⟨hf.1.const_mul c, by rw [intervalIntegral.integral_const_mul, hf.2]⟩

theorem const (B c : ℝ) : HasInt B (fun _ ↦ c) (c * B) := ⟨by simp, by simp [mul_comm]⟩

theorem step {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ B) {d : ℝ} (hd : 0 ≤ d) :
    HasInt B (fun z ↦ if z ≤ s then d else 0) (d * s) := by
  have e : (fun z ↦ if z ≤ s then d else 0) = fun z ↦ wt (fun _ : Unit ↦ d) fun _ ↦ z ≤ s := by
    funext z; simp [wt]
  rw [e]
  exact ⟨integrable_above (fun _ ↦ hd) (fun _ ↦ s) 0 B, by
    rw [integral_above (fun _ ↦ hd) (fun _ ↦ h0) fun _ ↦ h]; simp⟩

theorem mono (hf : HasInt B f I) (hg : HasInt B g J) (hB : 0 ≤ B)
    (h : ∀ z, 0 < z → z < B → f z ≤ g z) : I ≤ J := by
  rw [← hf.2, ← hg.2]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hB hf.1 hg.1 fun z hz ↦ h z hz.1 hz.2

end HasInt

variable {C V : Type*} [Fintype C] [Fintype V]

/-- Here x i is half the distance from o to candidate i, and t v is the distance from o to
voter v, after scaling. -/
structure Certificate (E : Ballots C V) where
  x : C → ℝ
  t : V → ℝ
  o : C
  x_nonneg : ∀ i, 0 ≤ x i
  x_o : x o = 0
  le : ∀ v i j, E.rank v i ≤ E.rank v j → x i ≤ t v + x j
  total : ∑ v, E.mass v * t v ≤ 1

namespace Certificate

variable {E : Ballots C V} (K : Certificate E)

/-- The least x j among the candidates j that voter v ranks no higher than c. -/
noncomputable def u (c : C) (v : V) : ℝ :=
  (Finset.univ.filter fun j ↦ E.rank v c ≤ E.rank v j).inf' ⟨c, by simp⟩ K.x

/-- The candidates near o. -/
noncomputable def near (z : ℝ) : Finset C := Finset.univ.filter fun j ↦ K.x j < z

/-- The mean of u over the voters. -/
noncomputable def mean (c : C) : ℝ := ∑ v, E.mass v * K.u c v

theorem mem_near {z : ℝ} {j : C} : j ∈ K.near z ↔ K.x j < z := by simp [near]

theorem u_lt {c : C} {v : V} {z : ℝ} : K.u c v < z ↔ E.Reach c (K.near z) v := by
  refine (Finset.inf'_lt_iff _).trans ?_
  simp [near, Ballots.Reach, and_comm]

theorem u_nonneg (c : C) (v : V) : 0 ≤ K.u c v :=
   (Finset.le_inf'_iff _ _).2 fun j _ ↦ K.x_nonneg j

theorem u_le {c j : C} {v : V} (h : E.rank v c ≤ E.rank v j) : K.u c v ≤ K.x j :=
  Finset.inf'_le _ (by simpa using h)

theorem x_le (c : C) (v : V) : K.x c ≤ K.t v + K.u c v := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ.filter fun j ↦
    E.rank v c ≤ E.rank v j) ⟨c, by simp⟩ K.x
  rw [u, h]
  exact K.le v c j (by simpa using hj)

omit [Fintype C] in
theorem t_nonneg (v : V) : 0 ≤ K.t v := by
  have := K.le v K.o K.o le_rfl
  linarith

omit [Fintype C] in
theorem x_top_le (v : V) : K.x (E.top v) ≤ K.t v := by
  have := K.le v _ K.o (E.top_le v _)
  rwa [K.x_o, add_zero] at this

theorem near_mono {y z : ℝ} (h : y ≤ z) : K.near y ⊆ K.near z := fun _ hj ↦
  K.mem_near.2 ((K.mem_near.1 hj).trans_le h)

theorem exists_bound : ∃ B, 1 ≤ B ∧ (∀ i, K.x i ≤ B) ∧ ∀ v, K.t v ≤ B := by
  refine ⟨1 + ∑ i, K.x i + ∑ v, K.t v, ?_, fun i ↦ ?_, fun v ↦ ?_⟩
  all_goals
    have h1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ K.x_nonneg i
    have h2 := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦ K.t_nonneg v
  · linarith
  · have := Finset.single_le_sum (fun i _ ↦ K.x_nonneg i) (Finset.mem_univ i)
    linarith
  · have := Finset.single_le_sum (fun i _ ↦ K.t_nonneg i) (Finset.mem_univ v)
    linarith

omit [Fintype C] in
theorem hasInt_below {y : V → ℝ} {B : ℝ} (h0 : ∀ v, 0 ≤ y v) (hB : ∀ v, y v ≤ B) :
    HasInt B (fun z ↦ wt E.mass fun v ↦ y v < z) (B - ∑ v, E.mass v * y v) :=
  ⟨integrable_below E.nonneg y 0 B, by rw [integral_below E.nonneg h0 hB, E.total, one_mul]⟩

theorem hasInt_p {B : ℝ} (hB : ∀ i, K.x i ≤ B) (c : C) :
    HasInt B (fun z ↦ E.p c (K.near z)) (B - K.mean c) := by
  have := hasInt_below (E := E) (K.u_nonneg c) fun v ↦ (K.u_le le_rfl).trans (hB c)
  simp only [u_lt] at this
  exact this

theorem hasInt_q {B : ℝ} (hB : ∀ i, K.x i ≤ B) :
    HasInt B (fun z ↦ E.q (K.near z)) (B - ∑ v, E.mass v * K.x (E.top v)) := by
  have := hasInt_below (E := E) (y := fun v ↦ K.x (E.top v)) (fun v ↦ K.x_nonneg _) fun v ↦ hB _
  simpa only [Ballots.q, mem_near] using this

omit [Fintype C] in
theorem mean_top_le : ∑ v, E.mass v * K.x (E.top v) ≤ 1 :=
  (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (K.x_top_le v) (E.nonneg v)).trans K.total

theorem x_le_mean (c : C) : K.x c ≤ 1 + K.mean c := by
  have : ∑ v, E.mass v * K.x c ≤ ∑ v, E.mass v * (K.t v + K.u c v) :=
    Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (K.x_le c v) (E.nonneg v)
  rw [← Finset.sum_mul, E.total, one_mul] at this
  simp only [mul_add, Finset.sum_add_distrib] at this
  have h := K.total
  unfold mean
  linarith

/-- A candidate that reaches every S almost as often as S has a first place is not far away. -/
theorem mean_le {c : C} {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1 / 4)
    (h : ∀ S, E.q S - d ≤ E.p c S) : K.x c ≤ 3 ∧ K.mean c ≤ 1 + 3 * d := by
  obtain ⟨B, hB, hx, -⟩ := K.exists_bound
  have key := ((K.hasInt_q hx).sub (K.hasInt_p hx c)).mono (.step (K.x_nonneg c) (hx c) hd)
    (by linarith) fun z _ _ ↦ by
      split_ifs with hz
      · linarith [h (K.near z)]
      · rw [E.p_of_mem (K.mem_near.2 (not_le.1 hz))]
        linarith [E.q_le_one (K.near z)]
  have h1 := K.mean_top_le
  have h2 := K.x_le_mean c
  have h3 := K.x_nonneg c
  have : K.x c ≤ 3 := by nlinarith
  exact ⟨this, by nlinarith⟩

/-- If F is the distribution function of a quantity with mean m, and F is larger than the one of
the first choices by a fixed part, up to an error d on [0,3], then the quantity is rarely 0. -/
theorem zero_le {F : ℝ → ℝ} {B m p₀ k d : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (hB : 3 ≤ B)
    (hx : ∀ i, K.x i ≤ B) (hF : HasInt B F (B - m)) (hF0 : ∀ z > 0, p₀ ≤ F z) (hp : p₀ ≤ 1)
    (h : ∀ z > 0, E.q (K.near z) + k * min (E.q (K.near z)) (1 - E.q (K.near z)) -
      (if z ≤ 3 then d else 0) ≤ F z) : k * p₀ ≤ (k + 1) * (1 - m + 3 * d) := by
  have hQ := K.hasInt_q hx
  have hD := (hF.sub hQ).add (.step (by norm_num) hB hd)
  have h1 := K.mean_top_le
  have hstep {d : ℝ} (hd : 0 ≤ d) := HasInt.step (B := B) (s := 1) zero_le_one (by linarith) hd
  by_cases hq : E.q (K.near 1) ≤ 1 / 2
  · by_cases hp0 : p₀ ≤ 0
    · have := (HasInt.const B 0).mono hD (by linarith) fun z hz _ ↦ by
        have h2 := h z hz
        have : 0 ≤ k * min (E.q (K.near z)) (1 - E.q (K.near z)) := mul_nonneg hk.le
          (le_min (E.q_nonneg _) (by linarith [E.q_le_one (K.near z)]))
        linarith
      nlinarith
    have := (hstep (mul_nonneg hk.le (not_le.1 hp0).le)).mono (hD.mul (k + 1)) (by linarith)
      fun z hz _ ↦ by
        have h2 := h z hz
        have h3 := E.q_nonneg (K.near z)
        have h4 := E.q_le_one (K.near z)
        have h7 : 0 ≤ if z ≤ 3 then d else 0 := by split_ifs <;> simp [hd]
        generalize (if z ≤ 3 then d else 0) = l at *
        by_cases hz1 : z ≤ 1
        · have h5 : E.q (K.near z) ≤ 1 / 2 := (E.q_mono (K.near_mono hz1)).trans hq
          rw [min_eq_left (by linarith)] at h2
          rw [ite_eq_left hz1]
          have h6 := mul_le_mul_of_nonneg_left (hF0 z hz) hk.le
          have := mul_nonneg hk.le h7
          linarith
        · have : 0 ≤ k * min (E.q (K.near z)) (1 - E.q (K.near z)) := mul_nonneg hk.le
            (le_min h3 (by linarith))
          rw [ite_eq_right hz1]
          exact mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have := (((HasInt.const B 1).sub hQ).mul k).mono
      ((hD.mul (k + 1)).add (hstep (mul_nonneg hk.le (sub_nonneg.2 hp)))) (by linarith)
      fun z hz _ ↦ by
        have h2 := h z hz
        have h3 := E.q_nonneg (K.near z)
        have h4 := E.q_le_one (K.near z)
        have h7 : 0 ≤ if z ≤ 3 then d else 0 := by split_ifs <;> simp [hd]
        generalize (if z ≤ 3 then d else 0) = l at *
        have h8 : 0 ≤ k * min (E.q (K.near z)) (1 - E.q (K.near z)) := mul_nonneg hk.le
          (le_min h3 (by linarith))
        have h9 : 0 ≤ F z - E.q (K.near z) + l := by linarith
        have h10 := mul_nonneg hk.le h9
        by_cases hz1 : z ≤ 1
        · rw [ite_eq_left hz1]
          have h6 := mul_le_mul_of_nonneg_left (hF0 z hz) hk.le
          have := mul_nonneg hk.le h7
          linarith
        · have h5 : 1 / 2 < E.q (K.near z) :=
            (not_le.1 hq).trans_le (E.q_mono (K.near_mono (not_le.1 hz1).le))
          rw [min_eq_right (by linarith)] at h2
          rw [ite_eq_right hz1]
          linarith
    nlinarith

end Certificate

end MetricVoting
