import NatCertificate

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (74 * (maximumGapScale / 10) : ℕ) 109412503200 =
      [0, 0, 14898723840, 14898723840, 24676011360, 24676011360, 40971490560, 40971490560, 43299416160, 43299416160, 54473459040, 54473459040, 58198140000, 81477396000, 81477396000, 85202076960, 85202076960, 121983301440, 121983301440, 140606706240, 140606706240] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 74 109412503200 = 36781224480 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 65 74 0 36781224480 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 65 74 1 36781224480 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 65 74 2 36781224480 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 65 74 3 36781224480 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 65 74 4 36781224480 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 65 74 5 36781224480 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 65 74 6 36781224480 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 65 74 7 36781224480 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 65 74 8 36781224480 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 65 74 9 36781224480 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 65 74 10 36781224480 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 65 74 11 36781224480 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 65 74 12 36781224480 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 65 74 13 36781224480 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 65 74 14 36781224480 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 65 74 15 36781224480 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 65 74 16 36781224480 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 65 74 17 36781224480 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 65 74 18 36781224480 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 65 74 19 36781224480 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 65 74 20 36781224480 = true := by
  decide +kernel

theorem exactSample_65_74 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((74 : ℕ) : ℝ)/10) =
      ((36781224480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 65 74 (by decide) 36781224480 109412503200 ?_ witnessGap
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
