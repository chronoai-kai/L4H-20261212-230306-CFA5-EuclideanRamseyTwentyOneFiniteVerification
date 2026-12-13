import NatCertificate

private theorem witnessPoints :
    intSortedPoints (44 * maximumGapScale : ℕ) 21
      (71 * (maximumGapScale / 10) : ℕ) 26538351840 =
      [0, 5587021440, 27935107200, 27935107200, 28633484880, 37014017040, 39109150080, 55870214400, 59362102800, 61224443280, 61457235840, 64017954000, 65181916800, 67044257280, 68673805200, 76355959680, 78916677840, 82641358800, 84503699280, 85667662080, 98471252880] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 44 71 26538351840 = 22348085760 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 44 71 0 22348085760 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 44 71 1 22348085760 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 44 71 2 22348085760 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 44 71 3 22348085760 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 44 71 4 22348085760 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 44 71 5 22348085760 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 44 71 6 22348085760 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 44 71 7 22348085760 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 44 71 8 22348085760 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 44 71 9 22348085760 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 44 71 10 22348085760 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 44 71 11 22348085760 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 44 71 12 22348085760 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 44 71 13 22348085760 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 44 71 14 22348085760 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 44 71 15 22348085760 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 44 71 16 22348085760 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 44 71 17 22348085760 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 44 71 18 22348085760 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 44 71 19 22348085760 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 44 71 20 22348085760 = true := by
  decide +kernel

theorem exactSample_44_71 :
    ramseyMaxGap ((44 : ℕ) : ℝ) 21 (((71 : ℕ) : ℝ)/10) =
      ((22348085760 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 44 71 (by decide) 22348085760 26538351840 ?_ witnessGap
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
