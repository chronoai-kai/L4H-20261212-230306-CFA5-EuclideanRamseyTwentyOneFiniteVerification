import TableIntervals

def accepted18 : List (ℕ × ℤ) :=
  [(2,9311702400),
  (3,8380532160),
  (29,9311702400),
  (61,9311702400),
  (87,8380532160),
  (88,9311702400)]

def rejected18_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,37246809600),
  (4,11174042880),
  (5,17459442000),
  (6,1396755360),
  (7,9311702400),
  (8,21501567360),
  (9,0),
  (10,2327925600),
  (11,27469522080),
  (12,0),
  (13,2327925600),
  (14,18623404800),
  (15,0),
  (16,28443018240),
  (17,4655851200),
  (18,4190266080),
  (19,2211529320),
  (20,0),
  (21,15427797840)]

def rejected18_1 : List (ℕ × ℤ) :=
  [(22,23279256000),
  (23,8380532160),
  (24,0),
  (25,4338406800),
  (26,10708457760),
  (27,2095133040),
  (28,16295479200),
  (30,6983776800),
  (31,15851057040),
  (32,12570798240),
  (33,28760462640),
  (34,30263032800),
  (35,12803590800),
  (36,0),
  (37,1862340480),
  (38,28866277440),
  (39,6983776800),
  (40,0),
  (41,9290539440),
  (42,1396755360)]

def rejected18_2 : List (ℕ × ℤ) :=
  [(43,19321782480),
  (44,25607181600),
  (45,0),
  (46,37246809600),
  (47,1629547920),
  (48,0),
  (49,11660790960),
  (50,2327925600),
  (51,13967553600),
  (52,26538351840),
  (53,1862340480),
  (54,4190266080),
  (55,8147739600),
  (56,32590958400),
  (57,21776685840),
  (58,8380532160),
  (59,5100273360),
  (60,0),
  (62,4655851200),
  (63,2095133040)]

def rejected18_3 : List (ℕ × ℤ) :=
  [(64,10242872640),
  (65,6666332400),
  (66,1396755360),
  (67,12570798240),
  (68,39574735200),
  (69,5523532560),
  (70,2327925600),
  (71,14782327560),
  (72,0),
  (73,465585120),
  (74,30770943840),
  (75,0),
  (76,2327925600),
  (77,6518191680),
  (78,1396755360),
  (79,25141596480),
  (80,0),
  (81,0),
  (82,33141195360),
  (83,11639628000)]

def rejected18_4 : List (ℕ × ℤ) :=
  [(84,0),
  (85,1163962800),
  (86,465585120),
  (89,25607181600)]

def rejected18 : List (ℕ × ℤ) := rejected18_0 ++ rejected18_1 ++ rejected18_2 ++ rejected18_3 ++ rejected18_4

theorem checked_keys_18 : (accepted18.map Prod.fst).toFinset ∪
    (rejected18.map Prod.fst).toFinset = Finset.range (5*18) := by
  decide +kernel

theorem period_card_18 : (tablePeriodIntervals 18 accepted18).card = 6 := by
  decide +kernel

theorem admissible_18 : ∀ entry ∈ accepted18, tableEntryAdmissible 18 entry := by
  intro entry member
  simp only [accepted18, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 18 rejected18_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 18 rejected18_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 18 rejected18_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 18 rejected18_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 18 rejected18_4 = true := by
  decide +kernel

theorem checked_rejections_18 : ∀ entry ∈ rejected18,
    (((18-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((18 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 18 (by decide)
  simp only [rejected18, rejectionChecks_append,
    show (rejectionChecks 18 rejected18_0) = true from rejection_0, show (rejectionChecks 18 rejected18_1) = true from rejection_1, show (rejectionChecks 18 rejected18_2) = true from rejection_2, show (rejectionChecks 18 rejected18_3) = true from rejection_3, show (rejectionChecks 18 rejected18_4) = true from rejection_4, Bool.and_true]
