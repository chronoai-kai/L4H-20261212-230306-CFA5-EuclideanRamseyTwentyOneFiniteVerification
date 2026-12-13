import NatCertificate

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 25374389040 =
      [0, 698377680, 698377680, 28633484880, 28633484880, 34686091440, 44230586400, 44230586400, 45394549200, 45394549200, 50981570640, 67044257280, 77752715040, 77752715040, 84969284400, 96608912400, 100100800800, 100100800800, 111274843680, 111274843680, 122914471680] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 6 25374389040 = 27935107200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 53 6 0 27935107200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 53 6 1 27935107200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 53 6 2 27935107200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 53 6 3 27935107200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 53 6 4 27935107200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 53 6 5 27935107200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 53 6 6 27935107200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 53 6 7 27935107200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 53 6 8 27935107200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 53 6 9 27935107200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 53 6 10 27935107200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 53 6 11 27935107200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 53 6 12 27935107200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 53 6 13 27935107200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 53 6 14 27935107200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 53 6 15 27935107200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 53 6 16 27935107200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 53 6 17 27935107200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 53 6 18 27935107200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 53 6 19 27935107200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 53 6 20 27935107200 = true := by
  decide +kernel

theorem exactSample_53_6 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((27935107200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 53 6 (by decide) 27935107200 25374389040 ?_ witnessGap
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
