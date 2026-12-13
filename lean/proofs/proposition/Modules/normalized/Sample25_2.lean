import NatCertificate

private theorem witnessPoints :
    intSortedPoints (25 * maximumGapScale : ℕ) 21
      (2 * (maximumGapScale / 10) : ℕ) 19787367600 =
      [0, 0, 5819814000, 5819814000, 13269175920, 13269175920, 16761064320, 16761064320, 16993856880, 16993856880, 29797447680, 29797447680, 37945187280, 37945187280, 39109150080, 39109150080, 44696171520, 44696171520, 46558512000, 52843911120, 52843911120] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 25 2 19787367600 = 12803590800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 25 2 0 12803590800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 25 2 1 12803590800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 25 2 2 12803590800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 25 2 3 12803590800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 25 2 4 12803590800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 25 2 5 12803590800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 25 2 6 12803590800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 25 2 7 12803590800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 25 2 8 12803590800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 25 2 9 12803590800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 25 2 10 12803590800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 25 2 11 12803590800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 25 2 12 12803590800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 25 2 13 12803590800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 25 2 14 12803590800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 25 2 15 12803590800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 25 2 16 12803590800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 25 2 17 12803590800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 25 2 18 12803590800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 25 2 19 12803590800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 25 2 20 12803590800 = true := by
  decide +kernel

theorem exactSample_25_2 :
    ramseyMaxGap ((25 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((12803590800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 25 2 (by decide) 12803590800 19787367600 ?_ witnessGap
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
