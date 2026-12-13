import NatCertificate

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (133 * (maximumGapScale / 10) : ℕ) 20951330400 =
      [0, 0, 698377680, 698377680, 17459442000, 17459442000, 23279256000, 27469522080, 27469522080, 40040320320, 40040320320, 42601038480, 42601038480, 60991650720, 60991650720, 76123167120, 76123167120, 90323513280, 90323513280, 120353753520, 120353753520] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 133 20951330400 = 30030240240 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 55 133 0 30030240240 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 55 133 1 30030240240 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 55 133 2 30030240240 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 55 133 3 30030240240 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 55 133 4 30030240240 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 55 133 5 30030240240 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 55 133 6 30030240240 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 55 133 7 30030240240 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 55 133 8 30030240240 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 55 133 9 30030240240 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 55 133 10 30030240240 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 55 133 11 30030240240 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 55 133 12 30030240240 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 55 133 13 30030240240 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 55 133 14 30030240240 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 55 133 15 30030240240 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 55 133 16 30030240240 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 55 133 17 30030240240 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 55 133 18 30030240240 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 55 133 19 30030240240 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 55 133 20 30030240240 = true := by
  decide +kernel

theorem exactSample_55_133 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((133 : ℕ) : ℝ)/10) =
      ((30030240240 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 55 133 (by decide) 30030240240 20951330400 ?_ witnessGap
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
