import NatCertificate

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 82990547640 =
      [0, 0, 11523231720, 17343045720, 26072766720, 26771144400, 31426995600, 38759961240, 42251849640, 43415812440, 47489682240, 49817607840, 52960307400, 54124270200, 55171836720, 56452195800, 83572529040, 83572529040, 107433766440, 120470149800, 121052131200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 7 82990547640 = 27120333240 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 55 7 0 27120333240 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 55 7 1 27120333240 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 55 7 2 27120333240 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 55 7 3 27120333240 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 55 7 4 27120333240 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 55 7 5 27120333240 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 55 7 6 27120333240 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 55 7 7 27120333240 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 55 7 8 27120333240 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 55 7 9 27120333240 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 55 7 10 27120333240 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 55 7 11 27120333240 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 55 7 12 27120333240 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 55 7 13 27120333240 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 55 7 14 27120333240 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 55 7 15 27120333240 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 55 7 16 27120333240 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 55 7 17 27120333240 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 55 7 18 27120333240 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 55 7 19 27120333240 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 55 7 20 27120333240 = true := by
  decide +kernel

theorem exactSample_55_7 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((27120333240 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 55 7 (by decide) 27120333240 82990547640 ?_ witnessGap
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
