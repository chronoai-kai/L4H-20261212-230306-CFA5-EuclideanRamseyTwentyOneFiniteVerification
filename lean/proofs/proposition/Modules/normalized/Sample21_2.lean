import NatCertificate

private theorem witnessPoints :
    intSortedPoints (21 * maximumGapScale : ℕ) 21
      (2 * (maximumGapScale / 10) : ℕ) 12296924640 =
      [0, 3943779840, 4108104000, 5888282400, 7230263040, 7805397600, 7805397600, 18486468000, 18897278400, 22430247840, 24648624000, 26017992000, 26264478240, 29824835040, 29906997120, 36123927840, 37767169440, 38260141920, 41135814720, 47161033920, 47489682240] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 21 2 12296924640 = 10681070400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 21 2 0 10681070400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 21 2 1 10681070400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 21 2 2 10681070400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 21 2 3 10681070400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 21 2 4 10681070400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 21 2 5 10681070400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 21 2 6 10681070400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 21 2 7 10681070400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 21 2 8 10681070400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 21 2 9 10681070400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 21 2 10 10681070400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 21 2 11 10681070400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 21 2 12 10681070400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 21 2 13 10681070400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 21 2 14 10681070400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 21 2 15 10681070400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 21 2 16 10681070400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 21 2 17 10681070400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 21 2 18 10681070400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 21 2 19 10681070400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 21 2 20 10681070400 = true := by
  decide +kernel

theorem exactSample_21_2 :
    ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((10681070400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 21 2 (by decide) 10681070400 12296924640 ?_ witnessGap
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
