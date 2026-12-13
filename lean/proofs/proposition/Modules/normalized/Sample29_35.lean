import NatCertificate

private theorem witnessPoints :
    intSortedPoints (29 * maximumGapScale : ℕ) 21
      (35 * (maximumGapScale / 10) : ℕ) 39574735200 =
      [0, 0, 3491888400, 3491888400, 4655851200, 9311702400, 9311702400, 10475665200, 10475665200, 19787367600, 19787367600, 23279256000, 23279256000, 39574735200, 39574735200, 48886437600, 48886437600, 64017954000, 64017954000, 66345879600, 66345879600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 29 35 39574735200 = 16295479200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 29 35 0 16295479200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 29 35 1 16295479200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 29 35 2 16295479200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 29 35 3 16295479200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 29 35 4 16295479200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 29 35 5 16295479200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 29 35 6 16295479200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 29 35 7 16295479200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 29 35 8 16295479200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 29 35 9 16295479200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 29 35 10 16295479200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 29 35 11 16295479200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 29 35 12 16295479200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 29 35 13 16295479200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 29 35 14 16295479200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 29 35 15 16295479200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 29 35 16 16295479200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 29 35 17 16295479200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 29 35 18 16295479200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 29 35 19 16295479200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 29 35 20 16295479200 = true := by
  decide +kernel

theorem exactSample_29_35 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((35 : ℕ) : ℝ)/10) =
      ((16295479200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 29 35 (by decide) 16295479200 39574735200 ?_ witnessGap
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
