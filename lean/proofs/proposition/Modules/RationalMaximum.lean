import CollisionMaximum
import RatGap

def rationalCollisionParameters (p m : ℕ) (u : ℚ) : List ℚ :=
  (List.range m).flatMap fun j =>
    (List.range j).flatMap fun i =>
      (List.range (j - i)).map fun (h : ℕ) =>
        (p : ℚ) * h / (j - i : ℕ) - u * (i + j : ℕ)

def rationalMaximumGap (p m : ℕ) (u : ℚ) : ℚ :=
  ((rationalCollisionParameters p m u).map (ratGap p m u)).foldl max 0

private theorem foldMaximum_le {α : Type*} [LinearOrder α] (xs : List α)
    (initial bound : α) (initial_le : initial ≤ bound)
    (members_le : ∀ x ∈ xs, x ≤ bound) : xs.foldl max initial ≤ bound := by
  induction xs generalizing initial with
  | nil => exact initial_le
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact ih _ (max_le initial_le (members_le x (by simp)))
      (fun y hy => members_le y (by simp [hy]))

private theorem le_foldMaximum_initial {α : Type*} [LinearOrder α] (ys : List α)
    (x : α) : x ≤ ys.foldl max x := by
  induction ys generalizing x with
  | nil => exact le_rfl
  | cons y ys ih => exact (le_max_left x y).trans (ih (max x y))

private theorem le_foldMaximum_of_mem {α : Type*} [LinearOrder α] (xs : List α)
    (initial : α) {a : α} (ha : a ∈ xs) : a ≤ xs.foldl max initial := by
  induction xs generalizing initial with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact (le_max_right _ _).trans (le_foldMaximum_initial xs _)
    · exact ih _ hmem

private theorem ratGap_nonneg (p : ℚ) (m : ℕ) (u b : ℚ) :
    0 ≤ ratGap p m u b := by
  unfold ratGap ratGapOfPoints
  generalize ((ratSortedPoints p m u b).zip (ratSortedPoints p m u b).tail).map
      (fun pair => pair.2 - pair.1) ++
      [p + (ratSortedPoints p m u b).headD 0 - (ratSortedPoints p m u b).getLastD 0] = xs
  exact le_foldMaximum_initial xs 0

theorem rationalMaximumGap_cast (p m : ℕ) (hp : 0 < p) (hm : 2 ≤ m) (u : ℚ) :
    (rationalMaximumGap p m u : ℝ) = ramseyMaxGap p m u := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hpQ : 0 < (p : ℚ) := by exact_mod_cast hp
  have hmpos : 0 < m := by omega
  obtain ⟨i, j, h, hij, hj, hh, hmax⟩ := ramsey_at_collision p m hp hm u
  let b : ℚ := (p : ℚ) * h / (j - i : ℕ) - u * (i + j : ℕ)
  have hb : b ∈ rationalCollisionParameters p m u := by
    unfold rationalCollisionParameters
    exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
      List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hij,
        List.mem_map.mpr ⟨h, List.mem_range.mpr hh, rfl⟩⟩⟩
  have hcast (c : ℚ) := ratGap_cast p hpQ m hmpos u c
  have hvalue : ramseyMaxGap p m u = (ratGap p m u b : ℝ) := by
    rw [hcast b, hmax]
    congr 1
    simp only [b, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
  rw [hvalue, Rat.cast_inj]
  unfold rationalMaximumGap
  apply le_antisymm
  · apply foldMaximum_le _ _ _ (ratGap_nonneg p m u b)
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    apply (Rat.cast_le (K := ℝ)).mp
    rw [hcast c, ← hvalue]
    have hbdd : BddAbove (Set.range fun β : ℝ => ramseyCircleGap p m u β) :=
      ⟨p, by
        rintro _ ⟨β, rfl⟩
        exact ramseyCircleGap_le_period hpR hmpos u β⟩
    exact le_csSup hbdd (Set.mem_range_self (c : ℝ))
  · apply le_foldMaximum_of_mem
    exact List.mem_map_of_mem hb
