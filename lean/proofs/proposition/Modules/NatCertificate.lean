import FastCertificate

def natSortedResidues (period length quadratic parameter : ℕ) : List ℕ :=
  List.insertionSort (· ≤ ·) ((List.range length).map fun index =>
    (quadratic * (index * index) + parameter * index) % period)

theorem natSortedResidues_eq (period length : ℕ) (quadratic parameter : ℤ)
    (positive : 0 < period) :
    (natSortedResidues period length ((-quadratic) % period).toNat
        ((-parameter) % period).toNat).map (fun x : ℕ => (x : ℤ)) =
      intSortedPoints period length quadratic parameter := by
  have hn : (period : ℤ) ≠ 0 := by exact_mod_cast positive.ne'
  unfold natSortedResidues intSortedPoints
  rw [List.map_insertionSort (· ≤ ·) (fun a b : ℤ => a ≤ b)]
  · congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    change (↑(((-quadratic) % period).toNat * (i * i) +
      ((-parameter) % period).toNat * i) : ℤ) % period =
      (-quadratic * (↑(i * i) : ℤ) - parameter * i) % period
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn), Int.toNat_of_nonneg (Int.emod_nonneg _ hn)]
    have left := (Int.mod_modEq (-quadratic) (period : ℤ)).mul
      (Int.ModEq.refl ((i : ℤ) * i))
    have right := (Int.mod_modEq (-parameter) (period : ℤ)).mul (Int.ModEq.refl (i : ℤ))
    have h := left.add right
    unfold Int.ModEq at h
    simpa only [sub_eq_add_neg, neg_mul] using h
  · intro a _ b _
    exact Int.ofNat_le.symm

def natGapsAtMost (period : ℕ) (points : List ℕ) (bound : ℕ) : Bool :=
  decide (period + points.headD 0 ≤ points.getLastD 0 + bound) &&
    (points.zip points.tail).all (fun pair => decide (pair.2 ≤ pair.1 + bound))

theorem natGapsAtMost_eq (period bound : ℕ) (points : List ℕ) :
    natGapsAtMost period points bound =
      intGapsAtMost period (points.map (fun x : ℕ => (x : ℤ))) bound := by
  unfold natGapsAtMost intGapsAtMost
  rw [← List.map_tail, List.zip_map, List.all_map]
  have first : (points.map (fun x : ℕ => (x : ℤ))).headD 0 = (points.headD 0 : ℤ) :=
    List.headD_map
  have last : (points.map (fun x : ℕ => (x : ℤ))).getLastD 0 = (points.getLastD 0 : ℤ) :=
    List.getLastD_map
  rw [first, last]
  congr 1
  · congr 1
    apply propext
    exact_mod_cast (show (↑period : ℤ) + ↑(points.headD 0) ≤ ↑(points.getLastD 0) + ↑bound ↔
      (↑period : ℤ) + ↑(points.headD 0) - ↑(points.getLastD 0) ≤ ↑bound by omega)
  · apply congrArg (fun f => (points.zip points.tail).all f)
    funext pair
    congr 1
    apply propext
    change pair.2 ≤ pair.1 + bound ↔ (↑pair.2 : ℤ) - ↑pair.1 ≤ ↑bound
    exact_mod_cast (show (↑pair.2 : ℤ) ≤ ↑pair.1 + ↑bound ↔ (↑pair.2 : ℤ) - ↑pair.1 ≤ ↑bound by omega)

def natColumnCheck (p j r bound : ℕ) : Bool :=
  let period := p * maximumGapScale
  let quadratic := j * (maximumGapScale / 10)
  let u := ((-(quadratic : ℤ)) % period).toNat
  (scaledCollisionColumn p j r).all (fun beta =>
    natGapsAtMost period (natSortedResidues period 21 u ((-beta) % period).toNat) bound)

theorem ramseySampleGap_eq_of_natChecks (p j : ℕ) (hp : 0 < p) (bound : ℕ) (beta : ℤ)
    (checks : ∀ r : Fin 21, natColumnCheck p j r bound = true)
    (attains : scaledGapAt p j beta = bound) :
    ramseyMaxGap (p : ℝ) 21 ((j : ℝ)/10) = (bound : ℝ)/maximumGapScale := by
  have hperiod : 0 < p * maximumGapScale := Nat.mul_pos hp (by decide)
  have hf (r : Fin 21) : fastColumnCheck p j r (bound : ℤ) = true := by
    simpa only [natColumnCheck, fastColumnCheck, natGapsAtMost_eq, natSortedResidues_eq _ _ _ _ hperiod]
      using checks r
  simpa using ramseySampleGap_eq_of_fastChecks p j hp bound beta (by omega) hf attains
