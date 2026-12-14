import PhaseSymmetry
import NatCertificate

inductive PhaseTree where
  | empty
  | node (key : ℤ) (left right : PhaseTree)

def PhaseTree.leaf (key : ℤ) : PhaseTree := .node key .empty .empty

def PhaseTree.contains (value : ℤ) : PhaseTree → Bool
  | .empty => false
  | .node key left right =>
    if value < key then left.contains value
    else if key < value then right.contains value
    else true

def PhaseTree.all (check : ℤ → Bool) : PhaseTree → Bool
  | .empty => true
  | .node key left right => check key && (left.all check && right.all check)

theorem PhaseTree.check_of_contains (tree : PhaseTree) (check : ℤ → Bool) (value : ℤ)
    (good : tree.all check = true) (found : tree.contains value = true) : check value = true := by
  induction tree with
  | empty => simp [PhaseTree.contains] at found
  | node key left right ihLeft ihRight =>
    simp only [PhaseTree.all, Bool.and_eq_true] at good
    simp only [PhaseTree.contains] at found
    split at found
    · exact ihLeft good.2.1 found
    · split at found
      · exact ihRight good.2.2 found
      · have equality : value = key := by omega
        rw [equality]
        exact good.1

def phaseNatAtMost (p j bound : ℕ) (phase : ℤ) : Bool :=
  let period := p * maximumGapScale
  let quadratic := j * (maximumGapScale / 10)
  natGapsAtMost period (natSortedResidues period 21 ((-(quadratic : ℤ)) % period).toNat
    ((-phase) % period).toNat) bound

private theorem pointGaps_le (period : ℤ) (xs : List ℤ) (bound : ℤ) (hn : 0 ≤ bound)
    (checked : intGapsAtMost period xs bound = true) : intGapOfPoints period xs ≤ bound := by
  unfold intGapsAtMost at checked
  rw [Bool.and_eq_true] at checked
  obtain ⟨wrap, paired⟩ := checked
  have hwrap := of_decide_eq_true wrap
  have hpaired := List.all_eq_true.mp paired
  have fold_bound (values : List ℤ) (initial : ℤ) (first : initial ≤ bound)
      (good : ∀ value ∈ values, value ≤ bound) : values.foldl max initial ≤ bound := by
    induction values generalizing initial with
    | nil => exact first
    | cons a rest ih =>
      exact ih _ (max_le first (good a (by simp)))
        (fun v hv => good v (List.mem_cons_of_mem _ hv))
  unfold intGapOfPoints
  apply fold_bound _ 0 hn
  intro value hv
  rcases List.mem_append.mp hv with h | h
  · obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp h
    exact of_decide_eq_true (hpaired pair hp)
  · obtain rfl := List.mem_singleton.mp h
    exact hwrap

private theorem phaseNatAtMost_sound (p j bound : ℕ) (hp : 0 < p) (phase : ℤ)
    (checked : phaseNatAtMost p j bound phase = true) :
    scaledGapAt p j phase ≤ bound := by
  have hperiod : 0 < p * maximumGapScale := Nat.mul_pos hp (by decide)
  simp only [phaseNatAtMost, natGapsAtMost_eq, natSortedResidues_eq _ _ _ _ hperiod] at checked
  exact pointGaps_le _ _ _ (Int.natCast_nonneg _) checked

def phaseColumnInTree (p j r : ℕ) (tree : PhaseTree) : Bool :=
  (scaledCollisionColumn p j r).all fun phase =>
    tree.contains (canonicalPhase (p * maximumGapScale) (j * (maximumGapScale / 10) : ℕ) phase)

private theorem canonicalScaledGap (p j : ℕ) (hp : 0 < p) (b : ℤ) :
    scaledGapAt p j (canonicalPhase (p * maximumGapScale) (j * (maximumGapScale / 10) : ℕ) b) =
      scaledGapAt p j b := by
  unfold scaledGapAt
  exact canonicalPhase_gap (p * maximumGapScale) (Nat.mul_pos hp (by decide)) _ _

theorem ramseySampleGap_eq_of_phaseTree (p j : ℕ) (hp : 0 < p) (bound : ℕ) (beta : ℤ)
    (tree : PhaseTree)
    (cover : ∀ r : Fin 21, phaseColumnInTree p j r tree = true)
    (bounds : tree.all (phaseNatAtMost p j bound) = true)
    (attains : scaledGapAt p j beta = bound) :
    ramseyMaxGap (p : ℝ) 21 ((j : ℝ)/10) = (bound : ℝ)/maximumGapScale := by
  apply ramseySampleGap_eq_of_columns p j hp bound beta (Int.natCast_nonneg _) _ attains
  intro r
  have hcover := cover r
  rw [phaseColumnInTree, List.all_eq_true] at hcover
  rw [scaledColumnCheck, List.all_eq_true]
  intro phase hphase
  have h := phaseNatAtMost_sound p j bound hp _ (tree.check_of_contains _ _ bounds (hcover phase hphase))
  rw [canonicalScaledGap p j hp] at h
  exact decide_eq_true h
