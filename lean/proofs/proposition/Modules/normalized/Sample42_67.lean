import NatCertificate

private theorem witnessPoints :
    intSortedPoints (42 * maximumGapScale : ℕ) 21
      (67 * (maximumGapScale / 10) : ℕ) 3026303280 =
      [0, 6983776800, 29331862560, 29331862560, 31659788160, 34918884000, 36315639360, 46092926880, 53076703680, 55870214400, 62388406080, 62853991200, 64250746560, 65181916800, 72165693600, 74028034080, 78218300160, 79149470400, 80546225760, 83805321600, 94513779360] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 42 67 3026303280 = 22348085760 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 42 67 0 22348085760 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 42 67 1 22348085760 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 42 67 2 22348085760 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 42 67 3 22348085760 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 42 67 4 22348085760 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 42 67 5 22348085760 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 42 67 6 22348085760 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 42 67 7 22348085760 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 42 67 8 22348085760 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 42 67 9 22348085760 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 42 67 10 22348085760 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 42 67 11 22348085760 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 42 67 12 22348085760 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 42 67 13 22348085760 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 42 67 14 22348085760 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 42 67 15 22348085760 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 42 67 16 22348085760 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 42 67 17 22348085760 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 42 67 18 22348085760 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 42 67 19 22348085760 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 42 67 20 22348085760 = true := by
  decide +kernel

theorem exactSample_42_67 :
    ramseyMaxGap ((42 : ℕ) : ℝ) 21 (((67 : ℕ) : ℝ)/10) =
      ((22348085760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 42 67 (by decide) 22348085760 3026303280 ?_ witnessGap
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
