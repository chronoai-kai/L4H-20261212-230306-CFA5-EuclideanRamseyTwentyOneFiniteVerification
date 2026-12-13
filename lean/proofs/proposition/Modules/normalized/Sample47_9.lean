import NatCertificate

private theorem witnessPoints :
    intSortedPoints (47 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 63168945840 =
      [0, 2218376160, 3423420000, 10461971520, 12872059200, 17034937920, 17938720800, 27661233600, 28263755520, 34097263200, 34398524160, 36343026720, 42039597600, 44148424320, 44148424320, 69426957600, 71234523360, 84106582560, 86817931200, 92624051520, 94130356320] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 47 9 63168945840 = 25278533280 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 47 9 0 25278533280 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 47 9 1 25278533280 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 47 9 2 25278533280 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 47 9 3 25278533280 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 47 9 4 25278533280 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 47 9 5 25278533280 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 47 9 6 25278533280 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 47 9 7 25278533280 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 47 9 8 25278533280 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 47 9 9 25278533280 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 47 9 10 25278533280 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 47 9 11 25278533280 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 47 9 12 25278533280 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 47 9 13 25278533280 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 47 9 14 25278533280 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 47 9 15 25278533280 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 47 9 16 25278533280 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 47 9 17 25278533280 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 47 9 18 25278533280 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 47 9 19 25278533280 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 47 9 20 25278533280 = true := by
  decide +kernel

theorem exactSample_47_9 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((25278533280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 47 9 (by decide) 25278533280 63168945840 ?_ witnessGap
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
