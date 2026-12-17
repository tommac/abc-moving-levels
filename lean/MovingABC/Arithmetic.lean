module
public import MovingABC.Height
/-! Arithmetic behind the two charges in §2. The estimates are for the
full sums. The omission lemma permits deleting any set of primes. -/
@[expose] public section
namespace MovingABC
noncomputable section
open Real Finset

def residue (m v : ℕ) : ℝ := ((m - v % m) % m : ℕ) / (m:ℝ)
def tame (m v : ℕ) : ℝ := 1 - (v.gcd m : ℝ) / m
def cost (w : ℕ → ℝ) (n : ℕ) := ∑ p ∈ n.primeFactors, w (n.factorization p) * log p
def theta (S : Finset ℕ) := ∑ p ∈ S, log (p:ℝ)
def beta (m : ℕ) : ℝ := 1 - 3 / (m:ℝ)
def bounded (m : ℕ) (w : ℕ → ℝ) := ∀ v, 0 ≤ w v ∧ w v ≤ 1 - 1 / (m:ℝ)

variable {m n a b c p : ℕ} {w : ℕ → ℝ}

theorem residue_bounded (hm : 0 < m) : bounded m (residue m) := by
  intro v
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have h : (((m - v % m) % m : ℕ) : ℝ) + 1 ≤ m := by
    exact_mod_cast Nat.mod_lt (m - v % m) hm
  unfold residue
  constructor
  · positivity
  · field_simp
    linarith

theorem tame_bounded (hm : 0 < m) : bounded m (tame m) := by
  intro v
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have h : (1:ℝ) ≤ v.gcd m := by exact_mod_cast Nat.gcd_pos_of_pos_right v hm
  have k : (v.gcd m:ℝ) ≤ m := by exact_mod_cast Nat.gcd_le_right v hm
  unfold tame
  exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr k),
    sub_le_sub_left (div_le_div_of_nonneg_right h hp.le) 1⟩

theorem residue_small {v : ℕ} (hv : 0 < v) (h : v ≤ m) :
    residue m v = 1 - (v:ℝ)/m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hv.trans_le h
  unfold residue
  rcases h.eq_or_lt with rfl|hh
  · simp [hp.ne']
  · rw [Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt (show m-v < m by omega), Nat.cast_sub h]
    field_simp

theorem omission (hw : bounded m w) (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ p ∈ n.primeFactors with P p, w (n.factorization p) * log p) ≤ cost w n :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun p _ _ => mul_nonneg (hw _).1 (log_natCast_nonneg p))

theorem cost_mul (w : ℕ → ℝ) (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    cost w (a*b) = cost w a + cost w b := by
  have dis := h.disjoint_primeFactors
  unfold cost
  rw [Nat.primeFactors_mul ha.ne' hb.ne', sum_union dis]
  congr 1
  · apply sum_congr rfl
    intro p hp
    have hx : ¬p ∣ b := fun d => disjoint_left.mp dis hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,d,hb.ne'⟩)
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hx, add_zero]
  · apply sum_congr rfl
    intro p hp
    have hx : ¬p ∣ a := fun d => disjoint_left.mp dis.symm hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,d,ha.ne'⟩)
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hx, zero_add]

theorem valuation_positive (hp : p ∈ n.primeFactors) : 0 < n.factorization p := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  exact Nat.pos_of_ne_zero hp

theorem scale_nonneg (hm : 0 < m) : 0 ≤ 1 - 1 / (m:ℝ) :=
  sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < m)).mpr (by exact_mod_cast hm))

theorem cost_log (hm : 0 < m) (hw : bounded m w) (hn : 0 < n) :
    cost w n ≤ (1-1/(m:ℝ)) * log n := by
  rw [← logFact hn.ne', mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hv : (1:ℝ) ≤ n.factorization p := by exact_mod_cast valuation_positive hp
  exact (mul_le_mul_of_nonneg_right (hw _).2 (log_natCast_nonneg p)).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (log_natCast_nonneg p) hv)
      (scale_nonneg hm))

theorem cost_support (hw : bounded m w) {S : Finset ℕ} (hS : n.primeFactors ⊆ S) :
    cost w n ≤ theta S := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hS (fun p _ _ => log_natCast_nonneg p))
  exact sum_le_sum fun p _ => mul_le_of_le_one_left (log_natCast_nonneg p)
    ((hw _).2.trans (sub_le_self _ (by positivity)))

theorem residue_identity (hn : 0 < n) (hcap : ∀ p ∈ n.primeFactors, n.factorization p ≤ m) :
    cost (residue m) n = theta n.primeFactors - log n / m := by
  unfold theta cost
  rw [← logFact hn.ne', div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  rw [residue_small (valuation_positive hp) (hcap _ hp)]
  ring

end
end MovingABC
