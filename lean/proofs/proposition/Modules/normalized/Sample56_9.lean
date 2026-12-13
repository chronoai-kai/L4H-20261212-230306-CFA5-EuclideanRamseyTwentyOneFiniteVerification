import NatCertificate

private theorem witnessPoints :
    intSortedPoints (56 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 23279256000 =
      [0, 0, 3724680960, 3724680960, 11872420560, 11872420560, 41669868240, 41669868240, 45627341760, 45627341760, 70768938240, 70768938240, 75424789440, 75424789440, 79149470400, 91953061200, 91953061200, 104989444560, 104989444560, 125475189840, 125475189840] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 56 9 23279256000 = 29797447680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 56 9 0 29797447680 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 56 9 1 29797447680 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 56 9 2 29797447680 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 56 9 3 29797447680 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 56 9 4 29797447680 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 56 9 5 29797447680 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 56 9 6 29797447680 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 56 9 7 29797447680 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 56 9 8 29797447680 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 56 9 9 29797447680 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 56 9 10 29797447680 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 56 9 11 29797447680 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 56 9 12 29797447680 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 56 9 13 29797447680 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 56 9 14 29797447680 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 56 9 15 29797447680 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 56 9 16 29797447680 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 56 9 17 29797447680 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 56 9 18 29797447680 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 56 9 19 29797447680 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 56 9 20 29797447680 = true := by
  decide +kernel

theorem exactSample_56_9 :
    ramseyMaxGap ((56 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((29797447680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 56 9 (by decide) 29797447680 23279256000 ?_ witnessGap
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
