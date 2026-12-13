import NatCertificate

private theorem witnessPoints :
    intSortedPoints (52 * maximumGapScale : ℕ) 21
      (77 * (maximumGapScale / 10) : ℕ) 22580878320 =
      [0, 0, 3724680960, 3724680960, 4190266080, 4190266080, 4655851200, 13036383360, 13036383360, 39574735200, 39574735200, 44230586400, 44230586400, 53076703680, 53076703680, 66578672160, 66578672160, 80546225760, 80546225760, 107084577600, 107084577600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 52 77 22580878320 = 26538351840 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 52 77 0 26538351840 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 52 77 1 26538351840 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 52 77 2 26538351840 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 52 77 3 26538351840 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 52 77 4 26538351840 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 52 77 5 26538351840 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 52 77 6 26538351840 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 52 77 7 26538351840 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 52 77 8 26538351840 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 52 77 9 26538351840 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 52 77 10 26538351840 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 52 77 11 26538351840 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 52 77 12 26538351840 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 52 77 13 26538351840 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 52 77 14 26538351840 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 52 77 15 26538351840 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 52 77 16 26538351840 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 52 77 17 26538351840 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 52 77 18 26538351840 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 52 77 19 26538351840 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 52 77 20 26538351840 = true := by
  decide +kernel

theorem exactSample_52_77 :
    ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((77 : ℕ) : ℝ)/10) =
      ((26538351840 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 52 77 (by decide) 26538351840 22580878320 ?_ witnessGap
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
