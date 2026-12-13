import NatCertificate

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 34686091440 =
      [0, 698377680, 698377680, 17459442000, 17459442000, 23046463440, 25374389040, 25607181600, 25607181600, 59129310240, 59129310240, 67044257280, 75657582000, 81477396000, 81477396000, 92651438880, 92651438880, 105920614800, 114766732080, 114766732080, 122914471680] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 6 34686091440 = 33522128640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 61 6 0 33522128640 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 61 6 1 33522128640 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 61 6 2 33522128640 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 61 6 3 33522128640 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 61 6 4 33522128640 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 61 6 5 33522128640 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 61 6 6 33522128640 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 61 6 7 33522128640 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 61 6 8 33522128640 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 61 6 9 33522128640 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 61 6 10 33522128640 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 61 6 11 33522128640 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 61 6 12 33522128640 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 61 6 13 33522128640 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 61 6 14 33522128640 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 61 6 15 33522128640 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 61 6 16 33522128640 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 61 6 17 33522128640 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 61 6 18 33522128640 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 61 6 19 33522128640 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 61 6 20 33522128640 = true := by
  decide +kernel

theorem exactSample_61_6 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((33522128640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 61 6 (by decide) 33522128640 34686091440 ?_ witnessGap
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
