import NatCertificate

private theorem witnessPoints :
    intSortedPoints (58 * maximumGapScale : ℕ) 21
      (119 * (maximumGapScale / 10) : ℕ) 6828581760 =
      [0, 232792560, 10475665200, 10553262720, 10553262720, 41902660800, 62698796160, 69527377920, 80003043120, 82874151360, 83417334000, 83417334000, 90013123200, 90245915760, 100488788400, 114145951920, 114533939520, 124156032000, 125009604720, 131217406320, 131915784000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 58 119 6828581760 = 31349398080 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 58 119 0 31349398080 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 58 119 1 31349398080 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 58 119 2 31349398080 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 58 119 3 31349398080 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 58 119 4 31349398080 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 58 119 5 31349398080 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 58 119 6 31349398080 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 58 119 7 31349398080 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 58 119 8 31349398080 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 58 119 9 31349398080 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 58 119 10 31349398080 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 58 119 11 31349398080 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 58 119 12 31349398080 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 58 119 13 31349398080 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 58 119 14 31349398080 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 58 119 15 31349398080 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 58 119 16 31349398080 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 58 119 17 31349398080 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 58 119 18 31349398080 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 58 119 19 31349398080 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 58 119 20 31349398080 = true := by
  decide +kernel

theorem exactSample_58_119 :
    ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((119 : ℕ) : ℝ)/10) =
      ((31349398080 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 58 119 (by decide) 31349398080 6828581760 ?_ witnessGap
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
