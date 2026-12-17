module
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.Ring
/-! Injectivity on the zero residue disc. We give the polynomial
difference factorization and the stronger equality of p-adic distances.
The two applications are the degree-four and degree-25 maps. -/
@[expose] public section
namespace MovingABC
noncomputable section
open Polynomial

variable {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]}

def zeroDisc (p : ℕ) [Fact p.Prime] : Set ℤ_[p] :=
  {x | PadicInt.toZMod x = 0}

def discRatio (f g : Polynomial ℤ_[p]) (x : ℤ_[p]) : ℚ_[p] :=
  ↑(x * f.eval x) / (↑(g.eval x) : ℚ_[p])

theorem disc_unit {z : ℤ_[p]} (hz : PadicInt.toZMod z ≠ 0) : IsUnit z := by
  by_contra h
  apply hz
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
  exact h

theorem disc_eval (f : Polynomial ℤ_[p]) (hx : x ∈ zeroDisc p) :
    PadicInt.toZMod (f.eval x) = PadicInt.toZMod (f.eval 0) := by
  change PadicInt.toZMod x = 0 at hx
  rw [← eval₂_at_apply, ← eval₂_at_apply PadicInt.toZMod 0, hx, map_zero]

theorem disc_difference (f g : Polynomial ℤ_[p])
    (hf : PadicInt.toZMod (f.eval 0) ≠ 0) (hg : PadicInt.toZMod (g.eval 0) ≠ 0)
    (hx : x ∈ zeroDisc p) (hy : y ∈ zeroDisc p) :
    ∃ u : ℤ_[p], IsUnit u ∧
      x * f.eval x * g.eval y - y * f.eval y * g.eval x = (x-y)*u := by
  obtain ⟨a, ha⟩ := sub_dvd_eval_sub x y f
  obtain ⟨b, hb⟩ := sub_dvd_eval_sub x y g
  refine ⟨f.eval x * g.eval y + y * (a * g.eval y - f.eval y * b), ?_, ?_⟩
  · apply disc_unit
    rw [map_add, map_mul, map_mul _ y, disc_eval f hx, disc_eval g hy,
      show PadicInt.toZMod y = 0 from hy, zero_mul, add_zero]
    exact mul_ne_zero hf hg
  · calc
      _ = (x-y)*(f.eval x * g.eval y) +
          y*((f.eval x - f.eval y)*g.eval y - f.eval y*(g.eval x - g.eval y)) := by ring
      _ = _ := by rw [ha,hb]; ring

theorem disc_isometry (f g : Polynomial ℤ_[p])
    (hf : PadicInt.toZMod (f.eval 0) ≠ 0) (hg : PadicInt.toZMod (g.eval 0) ≠ 0)
    (hx : x ∈ zeroDisc p) (hy : y ∈ zeroDisc p) :
    ‖discRatio f g x - discRatio f g y‖ = ‖x-y‖ := by
  obtain ⟨u, hu, h⟩ := disc_difference f g hf hg hx hy
  have ux := disc_unit (show PadicInt.toZMod (g.eval x) ≠ 0 by rw [disc_eval g hx]; exact hg)
  have uy := disc_unit (show PadicInt.toZMod (g.eval y) ≠ 0 by rw [disc_eval g hy]; exact hg)
  unfold discRatio
  rw [div_sub_div _ _ (PadicInt.coe_ne_zero.mpr ux.ne_zero) (PadicInt.coe_ne_zero.mpr uy.ne_zero),
    mul_comm (↑(g.eval x) : ℚ_[p]), ← PadicInt.coe_mul, ← PadicInt.coe_mul,
    ← PadicInt.coe_sub, h, norm_div, norm_mul, PadicInt.norm_coe,
    PadicInt.norm_coe, PadicInt.norm_coe, norm_mul, PadicInt.isUnit_iff.mp hu,
    PadicInt.isUnit_iff.mp ux, PadicInt.isUnit_iff.mp uy, mul_one, mul_one, div_one]

theorem disc_injective (f g : Polynomial ℤ_[p])
    (hf : PadicInt.toZMod (f.eval 0) ≠ 0) (hg : PadicInt.toZMod (g.eval 0) ≠ 0) :
    Set.InjOn (discRatio f g) (zeroDisc p) := by
  intro x hx y hy h
  have ht := disc_isometry f g hf hg hx hy
  rw [h, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at ht
  exact ht

def fiveFormF (a b : Polynomial ℤ_[3]) : Polynomial ℤ_[3] :=
  a^8 + 25*a^7*b + 40*a^6*b^2 - 65*a^5*b^3 - 275*a^4*b^4 -
  305*a^3*b^5 - 125*a^2*b^6 - 20*a*b^7 - 5*b^8

def fiveFormG (a b : Polynomial ℤ_[3]) : Polynomial ℤ_[3] :=
  a^8 - 17*a^7*b - 107*a^6*b^2 - 164*a^5*b^3 - 155*a^4*b^4 -
  164*a^3*b^5 - 107*a^2*b^6 - 17*a*b^7 + b^8

def phiTwo : ℤ_[3] → ℚ_[3] := discRatio ((2 - X)^3) ((2*X - 1)^3)
def phiFive : ℤ_[3] → ℚ_[3] :=
  discRatio ((fiveFormF X (1-X))^3) ((fiveFormG X (1-X))^3)

theorem phiTwo_injective : Set.InjOn phiTwo (zeroDisc 3) := by
  apply disc_injective
  · simp only [eval_pow, eval_sub, eval_ofNat, eval_X, sub_zero, map_pow, map_ofNat]
    decide
  · simp

theorem phiFive_injective : Set.InjOn phiFive (zeroDisc 3) := by
  apply disc_injective
  · simp [fiveFormF, map_ofNat]
    decide
  · simp [fiveFormG]

end
end MovingABC
