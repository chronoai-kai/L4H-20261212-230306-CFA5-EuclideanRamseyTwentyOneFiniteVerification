import SampleWitness
import GapSymmetry

private theorem phaseReverse_mem (p u b x : ℝ) :
    periodicMem p (ramseyPoints p 21 u (-b - 40*u)) (x + (400*u + 20*b)) ↔
      periodicMem p (ramseyPoints p 21 u b) x := by
  rw [ramseyPoints_periodic_mem, ramseyPoints_periodic_mem]
  constructor <;> rintro ⟨k, hk, z, h⟩
  · refine ⟨20-k, by omega, z, ?_⟩
    rw [Nat.cast_sub (by omega)]
    push_cast
    linear_combination h
  · refine ⟨20-k, by omega, z, ?_⟩
    rw [Nat.cast_sub (by omega)]
    push_cast
    linear_combination h

private theorem phaseGap_translate_le {p : ℝ} (hp : 0 < p) (u b b' δ : ℝ)
    (maps : ∀ x, periodicMem p (ramseyPoints p 21 u b') (x + δ) →
      periodicMem p (ramseyPoints p 21 u b) x) :
    ramseyCircleGap p 21 u b ≤ ramseyCircleGap p 21 u b' := by
  rw [ramseyCircleGap_eq_circularGap, ramseyCircleGap_eq_circularGap]
  obtain ⟨a,z,len,empty⟩ := circularGap_realized p hp (ramseyPoints p 21 u b)
    (ramseyPoints_length_pos p (by decide) u b) (ramseyPoints_ordered p 21 u b)
    (ramseyPoints_in_range hp 21 u b)
  have h := emptyArc_length_le p hp (ramseyPoints p 21 u b')
    (ramseyPoints_length_pos p (by decide) u b') (ramseyPoints_in_range hp 21 u b')
    (a+δ) (z+δ) (by
      intro x hx hr
      have hx' : periodicMem p (ramseyPoints p 21 u b') ((x-δ)+δ) := by
        rwa [sub_add_cancel]
      exact empty (x-δ) (maps (x-δ) hx') ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  linarith

theorem phaseGap_reverse {p : ℝ} (hp : 0 < p) (u b : ℝ) :
    ramseyCircleGap p 21 u (-b - 40*u) = ramseyCircleGap p 21 u b := by
  have h := phaseGap_translate_le hp u b (-b - 40*u) (400*u + 20*b)
    (fun x => (phaseReverse_mem p u b x).mp)
  have reverse := phaseGap_translate_le hp u (-b - 40*u) (-(-b - 40*u) - 40*u)
    (400*u + 20*(-b - 40*u)) (fun x => (phaseReverse_mem p u (-b - 40*u) x).mp)
  have twice : -(-b - 40*u) - 40*u = b := by ring
  rw [twice] at reverse
  exact le_antisymm reverse h

private theorem intGap_cast_real (P : ℕ) (hP : 0 < P) (U B : ℤ) :
    (intGap P 21 U B : ℝ) = ramseyCircleGap P 21 U B := by
  have integer := intGap_scale P 1 21 (by decide) U B
  simp only [Nat.mul_one, Nat.cast_one, div_one] at integer
  have real := congrArg (fun x : ℚ => (x : ℝ)) integer
  simpa only [ratGap_cast (P : ℚ) (Nat.cast_pos.mpr hP) 21 (by decide),
    Rat.cast_natCast, Rat.cast_intCast] using real.symm

private theorem normalizedPhase (P : ℕ) (hP : 0 < P) (U B : ℤ) :
    intGap P 21 U (B % (P : ℤ)) = intGap P 21 U B := by
  have hper := ramseyCircleGap_periodic (Nat.cast_pos.mpr hP : (0 : ℝ) < P)
    (m := 21) (by decide) (U : ℝ)
  have hB : (B : ℝ) = (B % (P : ℤ) : ℤ) + (B / (P : ℤ) : ℤ) * (P : ℝ) := by
    exact_mod_cast (show B = B % (P : ℤ) + (B / (P : ℤ)) * (P : ℤ) by
      exact (Int.emod_add_ediv_mul B (P : ℤ)).symm)
  apply Int.cast_injective (α := ℝ)
  rw [intGap_cast_real P hP, intGap_cast_real P hP, hB]
  simpa [zsmul_eq_mul] using
    (hper.zsmul (B / (P : ℤ)) (↑(B % (P : ℤ)) : ℝ)).symm

private theorem reversePhase (P : ℕ) (hP : 0 < P) (U B : ℤ) :
    intGap P 21 U (-B - 40*U) = intGap P 21 U B := by
  apply Int.cast_injective (α := ℝ)
  rw [intGap_cast_real P hP, intGap_cast_real P hP]
  push_cast
  exact phaseGap_reverse (Nat.cast_pos.mpr hP) U B

def canonicalPhase (P : ℕ) (U B : ℤ) : ℤ :=
  min (B % (P : ℤ)) ((-B - 40*U) % (P : ℤ))

theorem canonicalPhase_gap (P : ℕ) (hP : 0 < P) (U B : ℤ) :
    intGap P 21 U (canonicalPhase P U B) = intGap P 21 U B := by
  unfold canonicalPhase
  by_cases h : B % (P : ℤ) ≤ (-B - 40*U) % (P : ℤ)
  · rw [min_eq_left h, normalizedPhase P hP]
  · rw [min_eq_right (le_of_not_ge h), normalizedPhase P hP, reversePhase P hP]
