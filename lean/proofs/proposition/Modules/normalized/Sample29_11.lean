import NatCertificate

private theorem witnessPoints :
    intSortedPoints (29 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 8613324720 =
      [0, 465585120, 465585120, 16761064320, 16761064320, 18623404800, 18623404800, 27935107200, 27935107200, 37246809600, 37246809600, 40040320320, 52611118560, 52611118560, 56335799520, 58663725120, 58663725120, 59594895360, 59594895360, 62853991200, 62853991200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 29 11 8613324720 = 16295479200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 29 11 0 16295479200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 29 11 1 16295479200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 29 11 2 16295479200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 29 11 3 16295479200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 29 11 4 16295479200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 29 11 5 16295479200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 29 11 6 16295479200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 29 11 7 16295479200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 29 11 8 16295479200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 29 11 9 16295479200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 29 11 10 16295479200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 29 11 11 16295479200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 29 11 12 16295479200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 29 11 13 16295479200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 29 11 14 16295479200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 29 11 15 16295479200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 29 11 16 16295479200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 29 11 17 16295479200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 29 11 18 16295479200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 29 11 19 16295479200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 29 11 20 16295479200 = true := by
  decide +kernel

theorem exactSample_29_11 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((16295479200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 29 11 (by decide) 16295479200 8613324720 ?_ witnessGap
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
