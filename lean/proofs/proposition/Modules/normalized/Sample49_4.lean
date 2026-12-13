import NatCertificate

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 38410772400 =
      [0, 0, 12803590800, 12803590800, 27702314640, 27702314640, 33522128640, 33522128640, 35151676560, 35151676560, 59594895360, 59594895360, 74726411760, 74726411760, 78218300160, 78218300160, 89392343040, 89392343040, 93117024000, 104523859440, 104523859440] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 4 38410772400 = 24443218800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 49 4 0 24443218800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 49 4 1 24443218800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 49 4 2 24443218800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 49 4 3 24443218800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 49 4 4 24443218800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 49 4 5 24443218800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 49 4 6 24443218800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 49 4 7 24443218800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 49 4 8 24443218800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 49 4 9 24443218800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 49 4 10 24443218800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 49 4 11 24443218800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 49 4 12 24443218800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 49 4 13 24443218800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 49 4 14 24443218800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 49 4 15 24443218800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 49 4 16 24443218800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 49 4 17 24443218800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 49 4 18 24443218800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 49 4 19 24443218800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 49 4 20 24443218800 = true := by
  decide +kernel

theorem exactSample_49_4 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((24443218800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 49 4 (by decide) 24443218800 38410772400 ?_ witnessGap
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
