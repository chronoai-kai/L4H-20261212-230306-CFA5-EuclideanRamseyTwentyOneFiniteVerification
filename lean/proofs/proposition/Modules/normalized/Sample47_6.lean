import NatCertificate

private theorem witnessPoints :
    intSortedPoints (47 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 70885334520 =
      [0, 0, 8962513560, 14782327560, 22115293200, 22348085760, 26771144400, 32474562120, 35966450520, 37130413320, 40040320320, 42368245920, 44812567800, 45976530600, 46791304560, 48304456200, 71467315920, 71467315920, 91836664920, 102428726400, 103010707800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 47 6 70885334520 = 23162859720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 47 6 0 23162859720 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 47 6 1 23162859720 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 47 6 2 23162859720 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 47 6 3 23162859720 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 47 6 4 23162859720 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 47 6 5 23162859720 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 47 6 6 23162859720 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 47 6 7 23162859720 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 47 6 8 23162859720 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 47 6 9 23162859720 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 47 6 10 23162859720 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 47 6 11 23162859720 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 47 6 12 23162859720 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 47 6 13 23162859720 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 47 6 14 23162859720 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 47 6 15 23162859720 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 47 6 16 23162859720 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 47 6 17 23162859720 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 47 6 18 23162859720 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 47 6 19 23162859720 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 47 6 20 23162859720 = true := by
  decide +kernel

theorem exactSample_47_6 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((23162859720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 47 6 (by decide) 23162859720 70885334520 ?_ witnessGap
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
