module
public import MovingABC.Arithmetic

/-! Finite arithmetic for the cubic transformation of a weighted abc triple.
The pointwise bounds allow zero input valuation and arbitrary overlap of
the prime supports of the old product and the new cubic factor. -/

@[expose] public section
namespace MovingABC
noncomputable section
open Real Finset

variable {m n w : ℕ}

theorem cubic_sum {R : Type*} [CommRing R] (a b : R) :
    b * (2*a+b)^3 + (a+b) * (a-b)^3 = a * (a+2*b)^3 := by
  ring

theorem cubic_product {R : Type*} [CommRing R] (a b : R) :
    (b * (2*a+b)^3) * ((a+b) * (a-b)^3) * (a * (a+2*b)^3) =
      a*b*(a+b) * ((2*a+b)*(a-b)*(a+2*b))^3 := by
  ring

theorem residue_completion (hm : 0 < m) (v : ℕ) :
    m ∣ v + ((m - v % m) % m) := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod,
    Nat.add_sub_of_le (Nat.mod_lt v hm).le, Nat.mod_self]

theorem residue_cubic_scaled (hm : 3 < m) (v t : ℕ) :
    (m - (v + 3*t) % m) % m ≤ (m - v % m) % m + (m-3)*t := by
  have hp : 0 < m := by omega
  apply Nat.le_of_add_le_add_left (a := v + 3*t)
  apply Nat.le_of_lt_add_of_dvd _ (residue_completion hp _)
  · rw [show v + 3*t + ((m - v % m) % m + (m-3)*t) =
        v + ((m - v % m) % m) + m*t by
          rw [show m*t = (m-3)*t + 3*t by rw [← Nat.add_mul, Nat.sub_add_cancel hm.le]]
          omega]
    exact dvd_add (residue_completion hp v) (dvd_mul_right m t)
  · have h := Nat.mod_lt (m - (v + 3*t) % m) hp
    omega

theorem tame_cubic_scaled (hm : 3 < m) (h3 : 3 ∣ m) (v t : ℕ) :
    m - (v + 3*t).gcd m ≤ m - v.gcd m + (m-3)*t := by
  by_cases ht : t = 0
  · simp [ht]
  have hcost : m - 3 ≤ (m-3)*t := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ht)
  by_cases hd : v.gcd m ≤ m-3
  · omega
  have hsize : 6 ≤ m := by obtain ⟨u, hu⟩ := h3; omega
  have heq : v.gcd m = m := by
    exact Nat.le_antisymm (Nat.gcd_le_right _ (by omega))
      (Nat.le_of_lt_add_of_dvd (by omega) (Nat.gcd_dvd_right v m) (dvd_refl _))
  have hv : 3 ∣ v := dvd_trans h3 (Nat.gcd_eq_right_iff_dvd.mp heq)
  have hg : 3 ∣ (v + 3*t).gcd m := Nat.dvd_gcd (dvd_add hv (dvd_mul_right 3 t)) h3
  have hlow := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (v + 3*t) (by omega : 0 < m)) hg
  omega

theorem residue_cubic (hm : 3 < m) (v t : ℕ) :
    residue m (v + 3*t) ≤ residue m v + beta m * t := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h := Nat.cast_le (α := ℝ) |>.mpr (residue_cubic_scaled hm v t)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm.le, Nat.cast_ofNat] at h
  unfold residue beta
  field_simp
  linarith

theorem tame_cubic (hm : 3 < m) (h3 : 3 ∣ m) (v t : ℕ) :
    tame m (v + 3*t) ≤ tame m v + beta m * t := by
  have hpos : 0 < m := by omega
  have hp : (0:ℝ) < m := by exact_mod_cast hpos
  have h := Nat.cast_le (α := ℝ) |>.mpr (tame_cubic_scaled hm h3 v t)
  rw [Nat.cast_sub (Nat.gcd_le_right _ hpos), Nat.cast_add,
    Nat.cast_sub (Nat.gcd_le_right _ hpos), Nat.cast_mul, Nat.cast_sub hm.le,
    Nat.cast_ofNat] at h
  unfold tame beta
  field_simp
  linarith

end
end MovingABC
