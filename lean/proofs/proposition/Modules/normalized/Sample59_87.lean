import NatCertificate

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (87 * (maximumGapScale / 10) : ℕ) 25341132960 =
      [0, 5653533600, 7482618000, 11905676640, 16395247440, 17592466320, 34087482000, 36016334640, 41038002720, 44895708000, 53708569200, 54307178640, 56202775200, 66345879600, 70768938240, 75823862400, 80280177120, 91753524720, 93549353040, 123978666240, 123978666240] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 87 25341132960 = 30429313200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 59 87 0 30429313200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 59 87 1 30429313200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 59 87 2 30429313200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 59 87 3 30429313200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 59 87 4 30429313200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 59 87 5 30429313200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 59 87 6 30429313200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 59 87 7 30429313200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 59 87 8 30429313200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 59 87 9 30429313200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 59 87 10 30429313200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 59 87 11 30429313200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 59 87 12 30429313200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 59 87 13 30429313200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 59 87 14 30429313200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 59 87 15 30429313200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 59 87 16 30429313200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 59 87 17 30429313200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 59 87 18 30429313200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 59 87 19 30429313200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 59 87 20 30429313200 = true := by
  decide +kernel

theorem exactSample_59_87 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((87 : ℕ) : ℝ)/10) =
      ((30429313200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 59 87 (by decide) 30429313200 25341132960 ?_ witnessGap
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
