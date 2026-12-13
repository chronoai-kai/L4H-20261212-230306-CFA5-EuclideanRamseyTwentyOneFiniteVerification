import NatCertificate

private theorem witnessPoints :
    intSortedPoints (50 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 15907491600 =
      [0, 465585120, 1241560320, 26693546880, 26693546880, 27159132000, 39885125280, 40040320320, 40661100480, 41592270720, 54007873920, 73407253920, 74028034080, 77597520000, 78063105120, 78683885280, 93117024000, 93427414080, 98859240480, 99790410720, 112516404000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 50 7 15907491600 = 25451986560 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 50 7 0 25451986560 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 50 7 1 25451986560 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 50 7 2 25451986560 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 50 7 3 25451986560 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 50 7 4 25451986560 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 50 7 5 25451986560 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 50 7 6 25451986560 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 50 7 7 25451986560 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 50 7 8 25451986560 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 50 7 9 25451986560 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 50 7 10 25451986560 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 50 7 11 25451986560 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 50 7 12 25451986560 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 50 7 13 25451986560 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 50 7 14 25451986560 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 50 7 15 25451986560 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 50 7 16 25451986560 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 50 7 17 25451986560 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 50 7 18 25451986560 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 50 7 19 25451986560 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 50 7 20 25451986560 = true := by
  decide +kernel

theorem exactSample_50_7 :
    ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((25451986560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 50 7 (by decide) 25451986560 15907491600 ?_ witnessGap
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
