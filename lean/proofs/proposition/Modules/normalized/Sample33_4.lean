import NatCertificate

private theorem witnessPoints :
    intSortedPoints (33 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 14300114400 =
      [0, 1396755360, 1596291840, 4722363360, 6717728160, 7914947040, 25540669440, 25540669440, 26338815360, 32923519200, 34320274560, 36914248800, 37313321760, 40838466240, 44496635040, 55471141440, 56468823840, 58863261600, 61590260160, 70569401760, 71168011200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 33 4 14300114400 = 17625722400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 33 4 0 17625722400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 33 4 1 17625722400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 33 4 2 17625722400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 33 4 3 17625722400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 33 4 4 17625722400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 33 4 5 17625722400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 33 4 6 17625722400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 33 4 7 17625722400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 33 4 8 17625722400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 33 4 9 17625722400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 33 4 10 17625722400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 33 4 11 17625722400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 33 4 12 17625722400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 33 4 13 17625722400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 33 4 14 17625722400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 33 4 15 17625722400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 33 4 16 17625722400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 33 4 17 17625722400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 33 4 18 17625722400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 33 4 19 17625722400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 33 4 20 17625722400 = true := by
  decide +kernel

theorem exactSample_33_4 :
    ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((17625722400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 33 4 (by decide) 17625722400 14300114400 ?_ witnessGap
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
