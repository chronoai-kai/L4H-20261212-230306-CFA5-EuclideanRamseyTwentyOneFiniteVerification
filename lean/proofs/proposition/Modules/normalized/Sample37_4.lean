import NatCertificate

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 24443218800 =
      [0, 0, 3259095840, 3259095840, 4423058640, 4423058640, 6983776800, 26771144400, 26771144400, 33522128640, 33522128640, 41669868240, 41669868240, 49119230160, 49119230160, 59594895360, 59594895360, 60758858160, 60758858160, 78218300160, 78218300160] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 4 24443218800 = 19787367600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 37 4 0 19787367600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 37 4 1 19787367600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 37 4 2 19787367600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 37 4 3 19787367600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 37 4 4 19787367600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 37 4 5 19787367600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 37 4 6 19787367600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 37 4 7 19787367600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 37 4 8 19787367600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 37 4 9 19787367600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 37 4 10 19787367600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 37 4 11 19787367600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 37 4 12 19787367600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 37 4 13 19787367600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 37 4 14 19787367600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 37 4 15 19787367600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 37 4 16 19787367600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 37 4 17 19787367600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 37 4 18 19787367600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 37 4 19 19787367600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 37 4 20 19787367600 = true := by
  decide +kernel

theorem exactSample_37_4 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((19787367600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 37 4 (by decide) 19787367600 24443218800 ?_ witnessGap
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
