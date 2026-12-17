module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
/-! Self-contained extracts from the author's earlier Height/Frey.lean,
in a fresh namespace. No result depending on abc is imported. -/
@[expose] public section
namespace MovingABC
noncomputable section
open Real
theorem logFact {n : ℕ} (hn : n ≠ 0) :
    (∑ p ∈ n.primeFactors, (n.factorization p : ℝ)*log p) = log n := by
  have e : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn
  have he := congrArg (fun x : ℕ => log x) e
  simp only [Nat.cast_prod, Nat.cast_pow] at he
  rw [Real.log_prod] at he
  · simpa only [Real.log_pow] using he
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

def quad (a b : ℕ) := a^2+a*b+b^2

theorem noOddCancellation {a b : ℕ} (h : a.Coprime b) :
    (quad a b).Coprime (a*b*(a+b)) := by
  have h₁ : a.Coprime (quad a b) := by
    rw [show quad a b = b^2+a*(a+b) by unfold quad; ring,
      Nat.coprime_add_mul_left_right]
    exact h.pow_right 2
  have h₂ : b.Coprime (quad a b) := by
    rw [show quad a b = a^2+b*(a+b) by unfold quad; ring,
      Nat.coprime_add_mul_left_right]
    exact h.symm.pow_right 2
  have h₃ : (a+b).Coprime (quad a b) := by
    rw [show quad a b = a^2+(a+b)*b by unfold quad; ring,
      Nat.coprime_add_mul_left_right]
    exact (Nat.coprime_self_add_left.mpr h.symm).pow_right 2
  exact (h₁.symm.mul_right h₂.symm).mul_right h₃.symm

def jNum (a b : ℕ) := 256*(quad a b)^3
def jDen (a b : ℕ) := (a*b*(a+b))^2

theorem cancellation {a b : ℕ} (h : a.Coprime b) :
    (jNum a b).gcd (jDen a b) ∣ 256 := by
  have hc := ((noOddCancellation h).pow_left 3).pow_right 2
  unfold jNum jDen
  rw [hc.gcd_mul_right_cancel]
  exact Nat.gcd_dvd_left _ _

/-- Logarithmic height of j, represented by the explicit numerator
and denominator after cancellation of their common factor. -/
def jHeight (a b : ℕ) : ℝ :=
  log (max (jNum a b) (jDen a b) : ℕ) - log ((jNum a b).gcd (jDen a b))

theorem heightBounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    let L := log ((a+b : ℕ) : ℝ)
    6*L - log 256 ≤ jHeight a b ∧ jHeight a b ≤ 6*L + log 256 := by
  let c := a+b
  have hc : 0 < c := by unfold c; positivity
  have h₁ : c^2 ≤ 2*quad a b := by
    unfold c quad
    nlinarith [Nat.zero_le (a^2+b^2)]
  have h₂ : quad a b ≤ c^2 := by unfold c quad; nlinarith
  have h₃ : c^6 ≤ jNum a b := by
    calc
      _ = (c^2)^3 := by ring
      _ ≤ (2*quad a b)^3 := Nat.pow_le_pow_left h₁ 3
      _ ≤ _ := by unfold jNum; nlinarith [Nat.zero_le ((quad a b)^3)]
  have h₄ : jNum a b ≤ 256*c^6 := by
    rw [show c^6 = (c^2)^3 by ring]
    exact Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left h₂ 3)
  have h₅ : jDen a b ≤ c^6 := by
    have h₆ : a*b*(a+b) ≤ c^3 := by
      rw [pow_succ, sq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    rw [show c^6 = (c^3)^2 by ring]
    exact Nat.pow_le_pow_left h₆ 2
  have hN : 0 < jNum a b := lt_of_lt_of_le (by positivity) h₃
  have hg := Nat.gcd_pos_of_pos_left (jDen a b) hN
  have hlow := log_le_log (by positivity : 0 < (c:ℝ)^6)
    (by exact_mod_cast h₃ : (c:ℝ)^6 ≤ (jNum a b : ℝ))
  have hhigh := log_le_log (by positivity : 0 < (jNum a b : ℝ))
    (by exact_mod_cast h₄ : (jNum a b : ℝ) ≤ 256*(c:ℝ)^6)
  have hcommon := log_le_log (by positivity : 0 < ((jNum a b).gcd (jDen a b) : ℝ))
    (by exact_mod_cast Nat.le_of_dvd (by decide : 0 < 256) (cancellation h) :
      ((jNum a b).gcd (jDen a b) : ℝ) ≤ 256)
  rw [log_mul (by norm_num) (by positivity), log_pow] at hhigh
  rw [log_pow] at hlow
  norm_num only [Nat.cast_ofNat] at hhigh hlow
  unfold jHeight
  rw [max_eq_left (h₅.trans h₃)]
  exact ⟨sub_le_sub hlow hcommon, (sub_le_self _ (log_natCast_nonneg _)).trans
    (hhigh.trans_eq (add_comm _ _))⟩

end
end MovingABC
