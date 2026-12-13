import NatCertificate

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 25374389040 =
      [0, 16295479200, 16295479200, 22348085760, 22348085760, 55870214400, 55870214400, 56335799520, 72631278720, 72631278720, 74959204320, 74959204320, 92185853760, 116861865120, 116861865120, 123380056800, 123380056800, 123845641920, 142003461600, 142003461600, 150383993760] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 9 25374389040 = 33522128640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 65 9 0 33522128640 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 65 9 1 33522128640 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 65 9 2 33522128640 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 65 9 3 33522128640 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 65 9 4 33522128640 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 65 9 5 33522128640 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 65 9 6 33522128640 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 65 9 7 33522128640 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 65 9 8 33522128640 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 65 9 9 33522128640 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 65 9 10 33522128640 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 65 9 11 33522128640 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 65 9 12 33522128640 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 65 9 13 33522128640 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 65 9 14 33522128640 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 65 9 15 33522128640 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 65 9 16 33522128640 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 65 9 17 33522128640 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 65 9 18 33522128640 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 65 9 19 33522128640 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 65 9 20 33522128640 = true := by
  decide +kernel

theorem exactSample_65_9 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((33522128640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 65 9 (by decide) 33522128640 25374389040 ?_ witnessGap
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
