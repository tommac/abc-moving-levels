module
public import MovingABC.Charge
/-! Transfer from an ordinary excess estimate to all levels m ≥ M.
Only the finite arithmetic implication is proved here. -/
@[expose] public section
namespace MovingABC
noncomputable section
open Real Finset

variable {M m n a b c : ℕ} {w : ℕ → ℝ} {d X : ℝ}

theorem support_scaled (hw : bounded m w) (n : ℕ) :
    cost w n ≤ (1 - 1 / (m : ℝ)) * theta n.primeFactors := by
  unfold theta cost
  rw [mul_sum]
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hw _).2 (log_natCast_nonneg p)

theorem ordinary_transfer (hw : bounded m w) (c n : ℕ) :
    (1 - 1 / (m : ℝ)) * (log c - theta n.primeFactors) - 2 * log c / m ≤
      beta m * log c - cost w n := by
  unfold beta
  apply le_trans _ (sub_le_sub le_rfl (support_scaled hw n))
  exact le_of_eq (by ring)

/-- The input excess and height refer to one triple. Both costs
can vary with the level. The lower bound need not be positive. -/
theorem ordinary_tail (hw : bounded m w) (hM : 0 < M) (hm : M ≤ m)
    (hd : 0 ≤ d) (hex : d ≤ log c - theta n.primeFactors) (hX : log c ≤ X) :
    (1 - 1 / (M : ℝ)) * d - 2 * X / M ≤ beta m * log c - cost w n := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hm' : (M : ℝ) ≤ m := by exact_mod_cast hm
  refine le_trans ?_ (ordinary_transfer hw c n)
  refine sub_le_sub (mul_le_mul ?_ hex hd (scale_nonneg (hM.trans_le hm))) ?_
  · exact sub_le_sub le_rfl (one_div_le_one_div_of_le hM' hm')
  · exact (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (log_natCast_nonneg c))
      hM' hm').trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hX (by norm_num)) hM'.le)

theorem error_tail (ha : 0 < a) (hb : 0 < b) (hc : a+b = c) (h : a.Coprime b)
    (hw : bounded m w) (hM : 3 < M) (hm : M ≤ m)
    (hd : 0 ≤ d) (hex : d ≤ log c - theta (a*b*c).primeFactors) (hX : log c ≤ X)
    (P : ℕ → Prop) [DecidablePred P] :
    6 / beta m * ((1 - 1 / (M : ℝ)) * d - 2 * X / M) - log 256 ≤
      jHeight a b - 6 / beta m *
        ∑ p ∈ (a*b*c).primeFactors with P p, w ((a*b*c).factorization p) * log p := by
  have hm' : 3 < m := hM.trans_le hm
  have hβ : 0 < beta m := sub_pos.mpr ((div_lt_one (by positivity : 0 < (m:ℝ))).mpr
    (by exact_mod_cast hm'))
  have ht := ordinary_tail hw (by omega : 0 < M) hm hd hex hX
  exact (error_bound ha hb hc h hm' ht).trans (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left (omission hw _ P) (by positivity)))

/-- In the limit calculation the height is chosen with square root K/8
in units M/log M. This identity checks the resulting coefficient. -/
theorem transfer_coefficient (K κ : ℝ) :
    6 * (κ*K*(K/16) - 2*(K/8)^2) = (3*K^2/16)*(2*κ-1) := by ring

end
end MovingABC
