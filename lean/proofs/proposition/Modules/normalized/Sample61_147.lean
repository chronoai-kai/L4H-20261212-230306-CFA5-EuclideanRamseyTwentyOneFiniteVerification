import NatCertificate

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (147 * (maximumGapScale / 10) : ℕ) 90090720720 =
      [0, 3724680960, 17692234560, 22348085760, 37246809600, 71234523360, 71234523360, 73562448960, 79149470400, 81011810880, 86133247200, 97307290080, 106618992480, 108946918080, 109412503200, 114068354400, 122448886560, 125707982400, 130363833600, 131760588960, 135019684800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 147 90090720720 = 33987713760 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 61 147 0 33987713760 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 61 147 1 33987713760 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 61 147 2 33987713760 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 61 147 3 33987713760 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 61 147 4 33987713760 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 61 147 5 33987713760 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 61 147 6 33987713760 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 61 147 7 33987713760 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 61 147 8 33987713760 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 61 147 9 33987713760 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 61 147 10 33987713760 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 61 147 11 33987713760 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 61 147 12 33987713760 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 61 147 13 33987713760 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 61 147 14 33987713760 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 61 147 15 33987713760 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 61 147 16 33987713760 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 61 147 17 33987713760 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 61 147 18 33987713760 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 61 147 19 33987713760 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 61 147 20 33987713760 = true := by
  decide +kernel

theorem exactSample_61_147 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((147 : ℕ) : ℝ)/10) =
      ((33987713760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 61 147 (by decide) 33987713760 90090720720 ?_ witnessGap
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
