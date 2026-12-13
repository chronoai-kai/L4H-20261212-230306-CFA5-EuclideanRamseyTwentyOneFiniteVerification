import NatCertificate

private theorem witnessPoints :
    intSortedPoints (51 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 40738698000 =
      [0, 0, 10475665200, 10475665200, 25374389040, 25374389040, 32823750960, 32823750960, 33522128640, 33522128640, 59594895360, 59594895360, 77054337360, 77054337360, 78218300160, 78218300160, 89392343040, 89392343040, 93117024000, 106851785040, 106851785040] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 51 4 40738698000 = 26072766720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 51 4 0 26072766720 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 51 4 1 26072766720 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 51 4 2 26072766720 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 51 4 3 26072766720 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 51 4 4 26072766720 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 51 4 5 26072766720 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 51 4 6 26072766720 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 51 4 7 26072766720 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 51 4 8 26072766720 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 51 4 9 26072766720 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 51 4 10 26072766720 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 51 4 11 26072766720 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 51 4 12 26072766720 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 51 4 13 26072766720 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 51 4 14 26072766720 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 51 4 15 26072766720 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 51 4 16 26072766720 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 51 4 17 26072766720 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 51 4 18 26072766720 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 51 4 19 26072766720 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 51 4 20 26072766720 = true := by
  decide +kernel

theorem exactSample_51_4 :
    ramseyMaxGap ((51 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((26072766720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 51 4 (by decide) 26072766720 40738698000 ?_ witnessGap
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
