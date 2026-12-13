import NatCertificate

private theorem witnessPoints :
    intSortedPoints (40 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 55352897600 =
      [0, 827706880, 5509423920, 10346336000, 11587896320, 13579566000, 21649708080, 23072329280, 28452424000, 29305996720, 31866714880, 31996044080, 32280568320, 36134578480, 36134578480, 54964910000, 58663725120, 69010061120, 74804009280, 77933775920, 91384012720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 40 7 55352897600 = 18830331520 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 40 7 0 18830331520 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 40 7 1 18830331520 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 40 7 2 18830331520 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 40 7 3 18830331520 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 40 7 4 18830331520 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 40 7 5 18830331520 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 40 7 6 18830331520 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 40 7 7 18830331520 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 40 7 8 18830331520 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 40 7 9 18830331520 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 40 7 10 18830331520 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 40 7 11 18830331520 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 40 7 12 18830331520 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 40 7 13 18830331520 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 40 7 14 18830331520 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 40 7 15 18830331520 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 40 7 16 18830331520 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 40 7 17 18830331520 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 40 7 18 18830331520 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 40 7 19 18830331520 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 40 7 20 18830331520 = true := by
  decide +kernel

theorem exactSample_40_7 :
    ramseyMaxGap ((40 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((18830331520 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 40 7 (by decide) 18830331520 55352897600 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
