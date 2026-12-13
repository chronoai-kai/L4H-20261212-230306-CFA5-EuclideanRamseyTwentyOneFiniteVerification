import NatCertificate

private theorem witnessPoints :
    intSortedPoints (29 * maximumGapScale : ℕ) 21
      (70 * (maximumGapScale / 10) : ℕ) 42135453360 =
      [0, 232792560, 6285399120, 9078909840, 14898723840, 22115293200, 37712394720, 37712394720, 38177979840, 41902660800, 42601038480, 43299416160, 50748778080, 53076703680, 54240666480, 56103006960, 57034177200, 62621198640, 64250746560, 64483539120, 65181916800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 29 70 42135453360 = 15597101520 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 29 70 0 15597101520 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 29 70 1 15597101520 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 29 70 2 15597101520 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 29 70 3 15597101520 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 29 70 4 15597101520 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 29 70 5 15597101520 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 29 70 6 15597101520 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 29 70 7 15597101520 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 29 70 8 15597101520 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 29 70 9 15597101520 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 29 70 10 15597101520 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 29 70 11 15597101520 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 29 70 12 15597101520 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 29 70 13 15597101520 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 29 70 14 15597101520 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 29 70 15 15597101520 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 29 70 16 15597101520 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 29 70 17 15597101520 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 29 70 18 15597101520 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 29 70 19 15597101520 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 29 70 20 15597101520 = true := by
  decide +kernel

theorem exactSample_29_70 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((70 : ℕ) : ℝ)/10) =
      ((15597101520 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 29 70 (by decide) 15597101520 42135453360 ?_ witnessGap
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
