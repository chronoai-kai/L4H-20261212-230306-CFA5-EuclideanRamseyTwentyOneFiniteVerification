import NatCertificate

private theorem witnessPoints :
    intSortedPoints (47 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 50593583040 =
      [0, 0, 775975200, 7604556960, 12260408160, 17692234560, 20796135360, 23124060960, 24055231200, 25607181600, 26693546880, 28711082400, 50283192960, 50283192960, 56956579680, 67044257280, 73717644000, 93427414080, 96065729760, 101652751200, 103204701600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 47 8 50593583040 = 21572110560 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 47 8 0 21572110560 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 47 8 1 21572110560 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 47 8 2 21572110560 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 47 8 3 21572110560 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 47 8 4 21572110560 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 47 8 5 21572110560 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 47 8 6 21572110560 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 47 8 7 21572110560 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 47 8 8 21572110560 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 47 8 9 21572110560 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 47 8 10 21572110560 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 47 8 11 21572110560 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 47 8 12 21572110560 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 47 8 13 21572110560 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 47 8 14 21572110560 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 47 8 15 21572110560 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 47 8 16 21572110560 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 47 8 17 21572110560 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 47 8 18 21572110560 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 47 8 19 21572110560 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 47 8 20 21572110560 = true := by
  decide +kernel

theorem exactSample_47_8 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((21572110560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 47 8 (by decide) 21572110560 50593583040 ?_ witnessGap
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
