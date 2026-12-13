import NatCertificate

private theorem witnessPoints :
    intSortedPoints (60 * maximumGapScale : ℕ) 21
      (89 * (maximumGapScale / 10) : ℕ) 25374389040 =
      [0, 0, 4655851200, 6052606560, 6052606560, 7449361920, 7449361920, 16761064320, 16761064320, 48886437600, 48886437600, 53542288800, 53542288800, 64250746560, 64250746560, 79615055520, 79615055520, 93582609120, 93582609120, 125707982400, 125707982400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 60 89 25374389040 = 32125373280 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 60 89 0 32125373280 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 60 89 1 32125373280 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 60 89 2 32125373280 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 60 89 3 32125373280 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 60 89 4 32125373280 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 60 89 5 32125373280 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 60 89 6 32125373280 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 60 89 7 32125373280 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 60 89 8 32125373280 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 60 89 9 32125373280 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 60 89 10 32125373280 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 60 89 11 32125373280 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 60 89 12 32125373280 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 60 89 13 32125373280 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 60 89 14 32125373280 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 60 89 15 32125373280 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 60 89 16 32125373280 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 60 89 17 32125373280 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 60 89 18 32125373280 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 60 89 19 32125373280 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 60 89 20 32125373280 = true := by
  decide +kernel

theorem exactSample_60_89 :
    ramseyMaxGap ((60 : ℕ) : ℝ) 21 (((89 : ℕ) : ℝ)/10) =
      ((32125373280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 60 89 (by decide) 32125373280 25374389040 ?_ witnessGap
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
