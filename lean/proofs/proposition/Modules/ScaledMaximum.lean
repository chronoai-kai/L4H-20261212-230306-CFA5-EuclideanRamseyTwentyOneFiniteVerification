import RationalMaximum
import IntGap

def maximumGapScale : ℕ := 2327925600

def scaledCollisionColumn (p j r : ℕ) : List ℤ :=
  (List.range r).flatMap fun (l : ℕ) =>
    (List.range (r-l)).map fun (h : ℕ) =>
      (h : ℤ) * (p * (maximumGapScale / (r-l)) : ℕ) -
        (j * (maximumGapScale / 10) * (l+r) : ℕ)

def scaledCollisionParameters (p j : ℕ) : List ℤ :=
  (List.range 21).flatMap (scaledCollisionColumn p j)

def scaledMaximumGap (p j : ℕ) : ℤ :=
  let period := p * maximumGapScale
  let quadratic := j * (maximumGapScale / 10)
  ((scaledCollisionParameters p j).map (intGap period 21 quadratic)).foldl max 0

private theorem scale_multiple (d : ℕ) (hd : 0 < d) (hhi : d ≤ 20) :
    d ∣ maximumGapScale := by
  interval_cases d <;> decide

private theorem divideScale_cancel (d : ℕ) (hd : 0 < d) (hhi : d ≤ 20) :
    ((maximumGapScale / d : ℕ) : ℚ) * d = (maximumGapScale : ℚ) := by
  exact_mod_cast (Nat.div_mul_cancel (scale_multiple d hd hhi))

theorem sample_rescale (j : ℕ) :
    ((j * (maximumGapScale / 10) : ℕ) : ℚ) / maximumGapScale = (j : ℚ)/10 := by
  have heq := divideScale_cancel 10 (by decide) (by decide)
  have hs : (maximumGapScale : ℚ) ≠ 0 := by decide
  push_cast
  apply (div_eq_div_iff hs (by decide : (10 : ℚ) ≠ 0)).2
  linear_combination (j : ℚ) * heq

private theorem collision_rescale (p j l r h : ℕ) (hlr : l < r) (hr : r < 21) :
    (((h : ℤ) * (p * (maximumGapScale / (r-l)) : ℕ) -
      (j * (maximumGapScale / 10) * (l+r) : ℕ) : ℤ) : ℚ) / maximumGapScale =
      (p : ℚ) * h / (r-l : ℕ) - ((j : ℚ)/10) * (l+r : ℕ) := by
  have hs : (maximumGapScale : ℚ) ≠ 0 := by decide
  have hd : (0 : ℚ) < (r-l : ℕ) := Nat.cast_pos.mpr (by omega)
  have heq := divideScale_cancel (r-l) (by omega) (by omega)
  have hsample := sample_rescale j
  have hratio :
      ((maximumGapScale / (r-l) : ℕ) : ℚ) / maximumGapScale = 1 / (r-l : ℕ) := by
    apply (div_eq_div_iff hs hd.ne').mpr
    simpa using heq
  calc
    _ = (p : ℚ) * h * (((maximumGapScale / (r-l) : ℕ) : ℚ) / maximumGapScale) -
        (((j * (maximumGapScale / 10) : ℕ) : ℚ) / maximumGapScale) * (l+r : ℕ) := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      ring
    _ = _ := by rw [hratio, hsample]; ring

private theorem scaledCollisionParameters_cast (p j : ℕ) :
    (scaledCollisionParameters p j).map (fun n : ℤ => (n : ℚ) / maximumGapScale) =
    rationalCollisionParameters p 21 ((j : ℚ)/10) := by
  unfold scaledCollisionParameters scaledCollisionColumn rationalCollisionParameters
  simp only [List.map_flatMap, List.map_map]
  apply List.flatMap_congr
  intro r hr
  apply List.flatMap_congr
  intro l hl
  apply List.map_congr_left
  intro h _
  exact collision_rescale p j l r h (List.mem_range.mp hl) (List.mem_range.mp hr)

theorem scaledMaximumGap_eq (p j : ℕ) :
    ((scaledMaximumGap p j : ℤ) : ℚ) / maximumGapScale =
      rationalMaximumGap p 21 ((j : ℚ)/10) := by
  let f (n : ℤ) : ℚ := (n : ℚ) / maximumGapScale
  have hpos : (0 : ℚ) < maximumGapScale := by decide
  have fold_cast (xs : List ℤ) (t : ℤ) :
      f (xs.foldl max t) = (xs.map f).foldl max (f t) := by
    induction xs generalizing t with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, ih]
      congr 1
      change ((max t x : ℤ) : ℚ) / maximumGapScale = max (f t) (f x)
      rw [Int.cast_max, max_div_div_right hpos.le]
  have map_cast (params : List ℤ) :
      (params.map (intGap (p * maximumGapScale : ℕ) 21
        (j * (maximumGapScale / 10) : ℕ))).map f =
      (params.map f).map (ratGap p 21 ((j : ℚ)/10)) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro β _
    have hscaled := (intGap_scale p maximumGapScale 21 (by decide)
      (j * (maximumGapScale / 10) : ℕ) β).symm
    simpa only [Function.comp_apply, f, Int.cast_natCast, sample_rescale] using hscaled
  change f ((scaledCollisionParameters p j).map
    (intGap (p * maximumGapScale : ℕ) 21 (j * (maximumGapScale / 10) : ℕ)) |>.foldl max 0) =
    rationalMaximumGap p 21 ((j : ℚ)/10)
  rw [fold_cast, map_cast, scaledCollisionParameters_cast]
  simp only [rationalMaximumGap, f, Int.cast_zero, zero_div]
