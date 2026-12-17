module
public import MovingABC.Propagation

/-! Local gains for cubic multipliers. All costs are multiplied by the level
m. Inequalities are stated additively to avoid truncated savings in ℕ. -/
@[expose] public section
namespace MovingABC

variable {m v e t : ℕ}

/-- For a new prime a multiplier of valuation at least e+1 saves at
least (m-3)e-2 in scaled residue cost. -/
theorem residue_gain_scaled (hm : 6 ≤ m) (ht : e+1 ≤ t) :
    (m-3)*e + (m - (3*t) % m) % m ≤ (m-3)*t + 2 := by
  have h := Nat.mul_le_mul_left (m-3) ht
  rw [Nat.mul_succ] at h
  have hr := Nat.mod_lt (m - (3*t) % m) (show 0 < m by omega)
  omega

/-- The first full unit of gain follows by rounding to a multiple
of m. This includes the endpoint m = 6, t = 2. -/
theorem residue_full_gain_scaled (hm : 6 ≤ m) (ht : 2 ≤ t) :
    m + (m - (3*t) % m) % m ≤ (m-3)*t := by
  have h := Nat.mul_le_mul_left (m-3) ht
  rw [Nat.mul_two] at h
  have hr := Nat.mod_lt (m - (3*t) % m) (show 0 < m by omega)
  have he : (m-3)*t + 3*t = m*t := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 3 ≤ m)]
  have hd := dvd_add (dvd_refl m) (residue_completion (by omega : 0 < m) (3*t))
  have hu := Nat.le_of_lt_add_of_dvd (by omega) hd (dvd_mul_right m t)
  omega

/-- At levels divisible by three the new valuation has gcd at least
three with the level. -/
theorem tame_gain_scaled (hm : 6 ≤ m) (h3 : 3 ∣ m) (ht : e+1 ≤ t) :
    (m-3)*e + (m - (3*t).gcd m) ≤ (m-3)*t := by
  have h := Nat.mul_le_mul_left (m-3) ht
  rw [Nat.mul_succ] at h
  have hg : 3 ∣ (3*t).gcd m := Nat.dvd_gcd (dvd_mul_right 3 t) h3
  have hlow := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (3*t) (by omega : 0 < m)) hg
  omega

/-- A prime already in the support is charged at the linear input
allowance (m-1)v. The saving is at least one full unit. -/
theorem residue_overlap_gain_scaled (hm : 6 ≤ m) (hv : 1 ≤ v) (ht : 1 ≤ t) :
    m + (m - (v+3*t) % m) % m ≤ (m-3)*t + (m-1)*v := by
  have hr := Nat.mod_lt (m - (v+3*t) % m) (show 0 < m by omega)
  rcases hv.eq_or_lt with hv | hv
  · subst v
    rcases ht.eq_or_lt with ht | ht
    · subst t
      rw [Nat.mod_eq_of_lt (by omega : 1 + 3*1 < m),
        Nat.mod_eq_of_lt (by omega : m - (1 + 3*1) < m), Nat.mul_one, Nat.mul_one]
      omega
    · have h := Nat.mul_le_mul_left (m-3) (show 2 ≤ t by omega)
      rw [Nat.mul_two] at h
      rw [Nat.mul_one]
      omega
  · have h := Nat.mul_le_mul_left (m-1) (show 2 ≤ v by omega)
    rw [Nat.mul_two] at h
    have h' := Nat.le_mul_of_pos_right (m-3) ht
    omega

end MovingABC
