import NatCertificate

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (63 * (maximumGapScale / 10) : ℕ) 79581799440 =
      [0, 3658168800, 4655851200, 5986094400, 13368944160, 16361991360, 18822941280, 33788177280, 38244492000, 38776589280, 42235221600, 42235221600, 71899644960, 87197441760, 89192806560, 89525367360, 93649121280, 96110071200, 107483650560, 108481332960, 115731158400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 63 79581799440 = 29664423360 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 55 63 0 29664423360 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 55 63 1 29664423360 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 55 63 2 29664423360 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 55 63 3 29664423360 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 55 63 4 29664423360 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 55 63 5 29664423360 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 55 63 6 29664423360 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 55 63 7 29664423360 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 55 63 8 29664423360 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 55 63 9 29664423360 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 55 63 10 29664423360 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 55 63 11 29664423360 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 55 63 12 29664423360 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 55 63 13 29664423360 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 55 63 14 29664423360 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 55 63 15 29664423360 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 55 63 16 29664423360 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 55 63 17 29664423360 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 55 63 18 29664423360 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 55 63 19 29664423360 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 55 63 20 29664423360 = true := by
  decide +kernel

theorem exactSample_55_63 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((63 : ℕ) : ℝ)/10) =
      ((29664423360 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 55 63 (by decide) 29664423360 79581799440 ?_ witnessGap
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
