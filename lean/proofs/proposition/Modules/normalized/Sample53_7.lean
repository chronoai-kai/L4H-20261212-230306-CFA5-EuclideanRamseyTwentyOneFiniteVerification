import NatCertificate

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 22580878320 =
      [0, 6983776800, 6983776800, 8846117280, 8846117280, 34918884000, 34918884000, 40971490560, 47955267360, 47955267360, 52611118560, 52611118560, 71700108480, 85202076960, 85202076960, 93117024000, 93117024000, 99169630560, 104756652000, 104756652000, 111274843680] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 7 22580878320 = 26072766720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 53 7 0 26072766720 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 53 7 1 26072766720 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 53 7 2 26072766720 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 53 7 3 26072766720 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 53 7 4 26072766720 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 53 7 5 26072766720 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 53 7 6 26072766720 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 53 7 7 26072766720 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 53 7 8 26072766720 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 53 7 9 26072766720 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 53 7 10 26072766720 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 53 7 11 26072766720 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 53 7 12 26072766720 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 53 7 13 26072766720 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 53 7 14 26072766720 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 53 7 15 26072766720 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 53 7 16 26072766720 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 53 7 17 26072766720 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 53 7 18 26072766720 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 53 7 19 26072766720 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 53 7 20 26072766720 = true := by
  decide +kernel

theorem exactSample_53_7 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((26072766720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 53 7 (by decide) 26072766720 22580878320 ?_ witnessGap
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
