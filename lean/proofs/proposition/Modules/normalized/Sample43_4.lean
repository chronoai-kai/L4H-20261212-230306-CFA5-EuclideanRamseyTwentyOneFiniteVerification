import NatCertificate

private theorem witnessPoints :
    intSortedPoints (43 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 25689343680 =
      [0, 5148823680, 5751345600, 9174765600, 12543410880, 14652237600, 14652237600, 35192757600, 36699062400, 44997432480, 48475627200, 50392742400, 51296525280, 58143365280, 58444626240, 73480286880, 74849654880, 76657220640, 82545503040, 93774320640, 94979364480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 43 4 25689343680 = 20540520000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 43 4 0 20540520000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 43 4 1 20540520000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 43 4 2 20540520000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 43 4 3 20540520000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 43 4 4 20540520000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 43 4 5 20540520000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 43 4 6 20540520000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 43 4 7 20540520000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 43 4 8 20540520000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 43 4 9 20540520000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 43 4 10 20540520000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 43 4 11 20540520000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 43 4 12 20540520000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 43 4 13 20540520000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 43 4 14 20540520000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 43 4 15 20540520000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 43 4 16 20540520000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 43 4 17 20540520000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 43 4 18 20540520000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 43 4 19 20540520000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 43 4 20 20540520000 = true := by
  decide +kernel

theorem exactSample_43_4 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((20540520000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 43 4 (by decide) 20540520000 25689343680 ?_ witnessGap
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
