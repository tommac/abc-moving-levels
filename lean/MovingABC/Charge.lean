module
public import MovingABC.Arithmetic
/-! Both charge estimates for actual primitive triples under the log-gap hypothesis. -/
@[expose] public section
namespace MovingABC
noncomputable section
open Real Finset

variable {m a b c : ℕ} {T : ℝ} {S : Finset ℕ}

theorem close_pair (ha : 0 < a) (hb : 0 < b) (hc : a + b = c)
    (hgap : log ((c:ℝ)/b) ≤ exp (-T)) :
    log a ≤ log c - T ∧ 2*log c - exp (-T) ≤ log ((b*c:ℕ):ℝ) ∧ T ≤ log c := by
  have hc' : 0 < c := by omega
  have h : (a:ℝ)/c ≤ exp (-T) := by
    have h' := (one_sub_inv_le_log_of_pos (by positivity : 0 < (c:ℝ)/b)).trans hgap
    rw [inv_div] at h'
    have eq : (a:ℝ)/c = 1 - (b:ℝ)/c := by
      field_simp
      have hh : (a:ℝ) + b = c := by exact_mod_cast hc
      linarith
    exact eq.trans_le h'
  have hl := (log_le_iff_le_exp (by positivity : 0 < (a:ℝ)/c)).mpr h
  rw [log_div (by positivity) (by positivity)] at hl hgap
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
  exact ⟨by linarith, by linarith, by linarith [log_natCast_nonneg a]⟩

theorem charge_base {w : ℕ → ℝ} {d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : a+b = c) (h : a.Coprime b)
    (hm : 0 < m) (hw : bounded m w)
    (hgap : log ((c:ℝ)/b) ≤ exp (-T))
    (hs : cost w (b*c) ≤ theta S - d) :
    T - theta S - (2*log c + T)/m + d ≤ beta m * log c - cost w (a*b*c) := by
  have hp : a.Coprime c := by rw [← hc]; exact Nat.coprime_self_add_right.mpr h
  have hc' : 0 < c := by omega
  have h₁ := (cost_log hm hw ha).trans
    (mul_le_mul_of_nonneg_left (close_pair ha hb hc hgap).1 (scale_nonneg hm))
  rw [mul_assoc, cost_mul w ha (Nat.mul_pos hb hc') (h.mul_right hp)]
  unfold beta
  simp only [div_eq_mul_inv] at h₁ ⊢
  linarith only [h₁,hs]

theorem chargeG (ha : 0 < a) (hb : 0 < b) (hc : a+b = c) (h : a.Coprime b)
    (hm : 0 < m) (hgap : log ((c:ℝ)/b) ≤ exp (-T)) (hS : (b*c).primeFactors ⊆ S) :
    T - theta S - (2*log c + T)/m ≤ beta m * log c - cost (tame m) (a*b*c) := by
  have h₁ := cost_support (tame_bounded hm) hS
  simpa only [add_zero] using charge_base (d := 0) (S := S) ha hb hc h hm
    (tame_bounded hm) hgap (by rwa [sub_zero])

theorem chargeR (ha : 0 < a) (hb : 0 < b) (hc : a+b = c) (h : a.Coprime b)
    (hm : 0 < m) (hgap : log ((c:ℝ)/b) ≤ exp (-T)) (hS : (b*c).primeFactors ⊆ S)
    (hcap : ∀ p ∈ (b*c).primeFactors, (b*c).factorization p ≤ m) :
    T - theta S - (T + exp (-T))/m ≤ beta m * log c - cost (residue m) (a*b*c) := by
  have hc' : 0 < c := by omega
  have hs : cost (residue m) (b*c) ≤ theta S - log ((b*c:ℕ):ℝ)/m := by
    rw [residue_identity (Nat.mul_pos hb hc') hcap]
    exact sub_le_sub (sum_le_sum_of_subset_of_nonneg hS
      (fun p _ _ => log_natCast_nonneg p)) le_rfl
  have ht := charge_base ha hb hc h hm (residue_bounded hm) hgap hs
  have hx := div_le_div_of_nonneg_right (close_pair ha hb hc hgap).2.1
    (by positivity : 0 ≤ (m:ℝ))
  simp only [div_eq_mul_inv] at ht hx ⊢
  linarith only [ht,hx]

theorem error_bound {w : ℕ → ℝ} {d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : a+b = c) (h : a.Coprime b)
    (hm : 3 < m) (hd : d ≤ beta m * log c - cost w (a*b*c)) :
    6 / beta m * d - log 256 ≤ jHeight a b - 6 / beta m * cost w (a*b*c) := by
  have hβ : 0 < beta m := sub_pos.mpr ((div_lt_one (by positivity : 0 < (m:ℝ))).mpr
    (by exact_mod_cast hm))
  have ht := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 6 / beta m)
  rw [mul_sub, ← mul_assoc, div_mul_cancel₀ _ hβ.ne'] at ht
  have hh := (heightBounds ha hb h).1
  rw [hc] at hh
  linarith only [hh,ht]

end
end MovingABC
