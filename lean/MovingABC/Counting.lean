module
public import MovingABC.Height
/-! The conditional-threshold inequality, exact uniform-grid constant,
and exponential moment inequality from the counting arguments. -/
@[expose] public section
namespace MovingABC
noncomputable section
open Real Finset

variable {ι : Type*} {s : Finset ι} {w q : ι → ℝ} {Q : ℝ}

theorem threshold_variance (hw : ∑ i ∈ s, w i = 1) (hq : ∑ i ∈ s, w i * q i = Q) :
    2 * Q * (1 - Q) - (∑ i ∈ s, w i * (2 * q i * (1 - q i))) =
      2 * ∑ i ∈ s, w i * (q i - Q)^2 := by
  have he : (∑ i ∈ s, w i * (2 * q i * (1 - q i))) +
      2 * ∑ i ∈ s, w i * (q i - Q)^2 =
      (2 - 4 * Q) * (∑ i ∈ s, w i * q i) + 2 * Q^2 * ∑ i ∈ s, w i := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hw,hq] at he
  linarith only [he]

theorem threshold_jensen (h₀ : ∀ i ∈ s, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1)
    (hq : ∑ i ∈ s, w i * q i = Q) :
    (∑ i ∈ s, w i * (2 * q i * (1 - q i))) ≤ 2 * Q * (1 - Q) := by
  apply sub_nonneg.mp
  rw [threshold_variance hw hq]
  exact mul_nonneg (by norm_num) (sum_nonneg fun i hi => mul_nonneg (h₀ i hi) (sq_nonneg _))

theorem crossing_sum (M : ℕ) (x : ℝ) :
    (∑ j ∈ range M, 2 * ((j:ℝ)+1) * (x - (j+1))) =
      M * ((M:ℝ)+1) * (3*x-2*M-1) / 3 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem uniform_crossing (M : ℕ) :
    (∑ j ∈ range M, 2 * (1 - ((j:ℝ)+1)/(M+1)) * (1 - (1 - ((j:ℝ)+1)/(M+1)))) =
      M * ((M:ℝ)+2) / (3 * (M+1)) := by
  have hpos : 0 < (M:ℝ) + 1 := by positivity
  calc
    _ = (∑ j ∈ range M, 2 * ((j:ℝ)+1) * ((M+1) - (j+1))) * ((M:ℝ)+1)⁻¹^2 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      field_simp
      ring
    _ = _ := by rw [crossing_sum]; field_simp; ring

/-- The sum of conditional probabilities of crossing a threshold is at most
the uniform independent-pair mean distance. Threshold j stands for j+1. -/
theorem conditional_crossing (M : ℕ) (q : ℕ → ι → ℝ)
    (h₀ : ∀ i ∈ s, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1)
    (hq : ∀ j ∈ range M, ∑ i ∈ s, w i * q j i = 1 - ((j:ℝ)+1)/(M+1)) :
    (∑ j ∈ range M, ∑ i ∈ s, w i * (2 * q j i * (1 - q j i))) ≤
      M * ((M:ℝ)+2) / (3 * (M+1)) := by
  rw [← uniform_crossing]
  exact sum_le_sum fun j hj => threshold_jensen h₀ hw (hq j hj)

/-- Retained cell mass, using a bound Z on the sum of Boltzmann weights.
The input is an arbitrary finite collection of possible labels. -/
theorem cell_mass {u d Z P : ℝ} {r : ι → ℝ}
    (hu : 0 ≤ u) (hw : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1)
    (hd : ∑ i ∈ s, w i * r i ≤ d)
    (hP : ∀ i ∈ s, w i ≤ P) (hP₀ : 0 ≤ P)
    (hZ : ∑ i ∈ s, exp (-u * r i) ≤ Z) :
    exp (-u * d) ≤ P * Z := by
  calc
    _ ≤ ∑ i ∈ s, w i * ((u * (d-r i) + 1) * exp (-u*d)) := by
      have he : (∑ i ∈ s, w i * ((u * (d-r i) + 1) * exp (-u*d))) =
          ((u*d+1)*(∑ i ∈ s, w i) - u*(∑ i ∈ s, w i*r i))*exp (-u*d) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_mul]
        exact sum_congr rfl fun i _ => by ring
      rw [he, hw₁]
      exact le_mul_of_one_le_left (exp_pos _).le (by nlinarith [mul_le_mul_of_nonneg_left hd hu])
    _ ≤ ∑ i ∈ s, w i * exp (-u * r i) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
      refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      ring
    _ ≤ P * ∑ i ∈ s, exp (-u * r i) := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hP i hi) (exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ hP₀

end
end MovingABC
