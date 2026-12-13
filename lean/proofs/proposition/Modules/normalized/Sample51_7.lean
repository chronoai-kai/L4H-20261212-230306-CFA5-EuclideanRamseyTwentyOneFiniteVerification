import NatCertificate

private theorem witnessPoints :
    intSortedPoints (51 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 20252952720 =
      [0, 11639628000, 11639628000, 15829894080, 15829894080, 41902660800, 41902660800, 43299416160, 54939044160, 54939044160, 57266969760, 57266969760, 71700108480, 89857928160, 89857928160, 95444949600, 95444949600, 96841704960, 109412503200, 109412503200, 115930694880] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 51 7 20252952720 = 26072766720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 51 7 0 26072766720 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 51 7 1 26072766720 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 51 7 2 26072766720 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 51 7 3 26072766720 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 51 7 4 26072766720 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 51 7 5 26072766720 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 51 7 6 26072766720 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 51 7 7 26072766720 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 51 7 8 26072766720 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 51 7 9 26072766720 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 51 7 10 26072766720 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 51 7 11 26072766720 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 51 7 12 26072766720 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 51 7 13 26072766720 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 51 7 14 26072766720 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 51 7 15 26072766720 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 51 7 16 26072766720 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 51 7 17 26072766720 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 51 7 18 26072766720 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 51 7 19 26072766720 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 51 7 20 26072766720 = true := by
  decide +kernel

theorem exactSample_51_7 :
    ramseyMaxGap ((51 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((26072766720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 51 7 (by decide) 26072766720 20252952720 ?_ witnessGap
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
