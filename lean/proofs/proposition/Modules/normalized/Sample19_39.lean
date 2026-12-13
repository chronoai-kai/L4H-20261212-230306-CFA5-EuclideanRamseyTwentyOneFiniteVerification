import NatCertificate

private theorem witnessPoints :
    intSortedPoints (19 * maximumGapScale : ℕ) 21
      (39 * (maximumGapScale / 10) : ℕ) 2172730560 =
      [0, 232792560, 3491888400, 3569485920, 3569485920, 13967553600, 20796135360, 22968865920, 26460754320, 27003936960, 27547119600, 27547119600, 29487057600, 29719850160, 32978946000, 37324407120, 37712394720, 40350710400, 41204283120, 42756233520, 43454611200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 19 39 2172730560 = 10398067680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 19 39 0 10398067680 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 19 39 1 10398067680 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 19 39 2 10398067680 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 19 39 3 10398067680 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 19 39 4 10398067680 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 19 39 5 10398067680 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 19 39 6 10398067680 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 19 39 7 10398067680 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 19 39 8 10398067680 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 19 39 9 10398067680 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 19 39 10 10398067680 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 19 39 11 10398067680 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 19 39 12 10398067680 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 19 39 13 10398067680 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 19 39 14 10398067680 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 19 39 15 10398067680 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 19 39 16 10398067680 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 19 39 17 10398067680 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 19 39 18 10398067680 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 19 39 19 10398067680 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 19 39 20 10398067680 = true := by
  decide +kernel

theorem exactSample_19_39 :
    ramseyMaxGap ((19 : ℕ) : ℝ) 21 (((39 : ℕ) : ℝ)/10) =
      ((10398067680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 19 39 (by decide) 10398067680 2172730560 ?_ witnessGap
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
