import NatCertificate

private theorem witnessPoints :
    intSortedPoints (38 * maximumGapScale : ℕ) 21
      (61 * (maximumGapScale / 10) : ℕ) 53542288800 =
      [0, 232792560, 931170240, 5587021440, 8380532160, 13036383360, 19554575040, 20718537840, 28167899760, 48653645040, 48653645040, 52145533440, 54939044160, 60526065600, 65414709360, 71001730800, 78218300160, 79149470400, 79382262960, 81244603440, 84969284400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 38 61 53542288800 = 20485745280 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 38 61 0 20485745280 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 38 61 1 20485745280 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 38 61 2 20485745280 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 38 61 3 20485745280 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 38 61 4 20485745280 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 38 61 5 20485745280 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 38 61 6 20485745280 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 38 61 7 20485745280 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 38 61 8 20485745280 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 38 61 9 20485745280 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 38 61 10 20485745280 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 38 61 11 20485745280 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 38 61 12 20485745280 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 38 61 13 20485745280 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 38 61 14 20485745280 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 38 61 15 20485745280 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 38 61 16 20485745280 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 38 61 17 20485745280 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 38 61 18 20485745280 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 38 61 19 20485745280 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 38 61 20 20485745280 = true := by
  decide +kernel

theorem exactSample_38_61 :
    ramseyMaxGap ((38 : ℕ) : ℝ) 21 (((61 : ℕ) : ℝ)/10) =
      ((20485745280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 38 61 (by decide) 20485745280 53542288800 ?_ witnessGap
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
