module
public import MovingABC.Charge
/-! A refinement of the charge for levels below the maximum valuation.
It prices each extra block of m exponents separately and counts only the
primes actually appearing in the reduced pair. -/
@[expose] public section
namespace MovingABC
noncomputable section
open Real Finset

variable {m n v a b c : ℕ} {T : ℝ}

def overrun (m n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (((n.factorization p - 1) / m : ℕ) : ℝ) * log p

theorem residue_blocks (hm : 0 < m) (hv : 0 < v) :
    residue m v = 1 - (v:ℝ)/m + (((v-1)/m : ℕ) : ℝ) := by
  let r := (v-1)%m + 1
  let q := (v-1)/m
  have hr : 0 < r := Nat.succ_pos _
  have hs : r ≤ m := Nat.mod_lt (v-1) hm
  have he : v = r + m*q := by
    dsimp [r, q]
    have := Nat.mod_add_div (v-1) m
    omega
  have he' : (v:ℝ) = (r:ℝ) + (m:ℝ)*q := by exact_mod_cast he
  have hmod : v%m = r%m := by
    conv => lhs; rw [he]
    simp
  have hw : residue m v = residue m r := by unfold residue; rw [hmod]
  change residue m v = 1 - (v:ℝ)/m + (q:ℝ)
  rw [hw, residue_small hr hs, he']
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  field_simp
  ring

theorem residue_exact (hm : 0 < m) (hn : 0 < n) :
    cost (residue m) n = theta n.primeFactors - log n / m + overrun m n := by
  unfold theta cost overrun
  rw [← logFact hn.ne', div_eq_mul_inv, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [residue_blocks hm (valuation_positive hp)]
  ring

theorem overrun_vanishes (hcap : ∀ p ∈ n.primeFactors, n.factorization p ≤ m) :
    overrun m n = 0 := by
  apply sum_eq_zero
  intro p hp
  have := hcap p hp
  have := valuation_positive hp
  rw [Nat.div_eq_of_lt (show n.factorization p - 1 < m by omega), Nat.cast_zero, zero_mul]

/-- The charge bound without any maximum-exponent hypothesis. -/
theorem chargeR_uncapped (ha : 0 < a) (hb : 0 < b) (hc : a+b = c) (h : a.Coprime b)
    (hm : 0 < m) (hgap : log ((c:ℝ)/b) ≤ exp (-T)) :
    T - theta (b*c).primeFactors - (T + exp (-T))/m - overrun m (b*c) ≤
      beta m * log c - cost (residue m) (a*b*c) := by
  have hc' : 0 < c := by omega
  have hs : cost (residue m) (b*c) ≤
      theta (b*c).primeFactors - (log ((b*c:ℕ):ℝ)/m - overrun m (b*c)) := by
    rw [residue_exact hm (Nat.mul_pos hb hc')]
    exact le_of_eq (by ring)
  have ht := charge_base ha hb hc h hm (residue_bounded hm) hgap hs
  have hx := div_le_div_of_nonneg_right (close_pair ha hb hc hgap).2.1
    (by positivity : 0 ≤ (m:ℝ))
  simp only [div_eq_mul_inv] at ht hx ⊢
  linarith only [ht,hx]

/-- Uniformly valid even after omitting a prime set depending on the level. -/
theorem errorR_uncapped (ha : 0 < a) (hb : 0 < b) (hc : a+b = c) (h : a.Coprime b)
    (hm : 3 < m) (hgap : log ((c:ℝ)/b) ≤ exp (-T)) (P : ℕ → Prop) [DecidablePred P] :
    6 / beta m * (T - theta (b*c).primeFactors - (T + exp (-T))/m - overrun m (b*c))
      - log 256 ≤ jHeight a b - 6 / beta m *
        ∑ p ∈ (a*b*c).primeFactors with P p, residue m ((a*b*c).factorization p) * log p := by
  have hβ : 0 < beta m := sub_pos.mpr ((div_lt_one (by positivity : 0 < (m:ℝ))).mpr
    (by exact_mod_cast hm))
  have hm' : 0 < m := by omega
  exact (error_bound ha hb hc h hm (chargeR_uncapped ha hb hc h hm' hgap)).trans
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (omission (residue_bounded hm') _ P)
      (by positivity)))

end
end MovingABC
