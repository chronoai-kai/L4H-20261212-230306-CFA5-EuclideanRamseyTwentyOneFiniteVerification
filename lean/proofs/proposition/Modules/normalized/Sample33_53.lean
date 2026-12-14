import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 698377680 (.node 166280400 (.node 116396280 (.leaf 85765680) (.leaf 133024320)) (.node 232792560 (.leaf 199536480) (.leaf 561440880))) (.node 917476560 (.node 853572720 (.leaf 775975200) (.leaf 913263120)) (.node 1163962800 (.leaf 1047566520) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1784742960 (.node 1571349780 (.node 1496523600 (.leaf 1454953500) (.leaf 1563035760)) (.node 1707145440 (.leaf 1629547920) .empty)) (.node 2095133040 (.node 1951876080 (.leaf 1862340480) (.leaf 1978736760)) (.node 2327925600 (.leaf 2240628390) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1430011440 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2926535040 (.node 2860022880 (.node 2715913200 (.leaf 2642880240) (.leaf 2793510720)) (.node 2909907000 (.leaf 2893278960) .empty)) (.node 3026303280 (.node 2990489040 (.leaf 2959791120) (.leaf 2998915920)) (.node 3579185610 (.leaf 3491888400) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4112668560 (.node 3841077240 (.node 3712428720 (.leaf 3706773840) (.leaf 3724680960)) (.node 4029102000 (.leaf 3957473520) .empty)) (.node 4290034320 (.node 4223522160 (.leaf 4129004880) (.leaf 4248464220)) (.node 4364860500 (.leaf 4356546480) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3647083440 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2560718160 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5067714960 (.node 4772247480 (.node 4655851200 (.leaf 4578253680) (.leaf 4745386800)) (.node 5043838800 (.leaf 4888643760) .empty)) (.node 5436390960 (.node 5121436320 (.leaf 5080355280) (.leaf 5354228880)) (.node 5587021440 (.leaf 5509423920) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6285399120 (.node 5783999760 (.node 5686789680 (.leaf 5653533600) (.leaf 5703417720)) (.node 5975009040 (.leaf 5819814000) .empty)) (.node 6634587960 (.node 6440594160 (.leaf 6372696330) (.leaf 6518191680)) (.node 6822612720 (.leaf 6750984240) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5620277520 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 7371764400 (.node 7083545040 (.node 7017032880 (.leaf 6950520720) (.leaf 7041974940)) (.node 7216569360 (.leaf 7161794640) .empty)) (.node 7711253550 (.node 7517830320 (.leaf 7449361920) (.leaf 7682154480)) (.node 7861225680 (.leaf 7755667920) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 8413788240 (.node 8302934640 (.node 8172244080 (.leaf 8147739600) (.leaf 8264135880)) (.node 8380532160 (.leaf 8347276080) .empty)) (.node 8613324720 (.node 8458129680 (.leaf 8447044320) (.leaf 8496928440)) (.node 9049810770 (.leaf 8899838640) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7914947040 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6925578660 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4423058640 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 9677519280 (.node 9544494960 (.node 9311702400 (.leaf 9234104880) (.leaf 9389299920)) (.node 9616123440 (.leaf 9599269680) .empty)) (.node 9835485660 (.node 9744031440 (.leaf 9719089380) (.leaf 9810543600)) (.node 9938451600 (.leaf 9877055760) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 10654736400 (.node 10320470160 (.node 10165275120 (.leaf 10010080080) (.leaf 10242872640)) (.node 10592061480 (.leaf 10475665200) .empty)) (.node 11107530720 (.node 10977064560 (.leaf 10941250320) (.leaf 11057646600)) (.node 11174042880 (.leaf 11140786800) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 9955305360 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 11872420560 (.node 11693349360 (.node 11639628000 (.leaf 11406835440) (.leaf 11680709040)) (.node 11843321490 (.leaf 11798907120) .empty)) (.node 12182810640 (.node 12036744720 (.leaf 11988816840) (.leaf 12105213120)) (.node 12338005680 (.leaf 12215483280) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 12803590800 (.node 12604054320 (.node 12512600100 (.leaf 12471030000) (.leaf 12537542160)) (.node 12731962320 (.leaf 12648395760) .empty)) (.node 13181878710 (.node 13036383360 (.leaf 12919987080) (.leaf 13113980880)) (.node 13579566000 (.leaf 13269175920) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 12404517840 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 11251640400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 13967553600 (.node 13867785360 (.node 13834529280 (.leaf 13770575280) (.leaf 13851157320)) (.node 13934297520 (.leaf 13901041440) .empty)) (.node 14433138720 (.node 14118184080 (.leaf 14045151120) (.leaf 14200346160)) (.node 14510736240 (.leaf 14474219760) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 15198028560 (.node 14976321360 (.node 14809188240 (.leaf 14782327560) (.leaf 14898723840)) (.node 15189714540 (.leaf 15131516400) .empty)) (.node 15525473040 (.node 15306110820 (.leaf 15264540720) (.leaf 15331052880)) (.node 15713497800 (.leaf 15597101520) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 14665931280 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 16258722480 (.node 15975389430 (.node 15847801200 (.leaf 15842146320) (.leaf 15907491600)) (.node 16199623440 (.leaf 16062686640) .empty)) (.node 16594783920 (.node 16555659120 (.leaf 16528271760) (.leaf 16564086000)) (.node 16644668040 (.leaf 16628040000) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 17313946650 (.node 16916259360 (.node 16838661840 (.leaf 16761064320) (.leaf 16886414160)) (.node 17226649440 (.leaf 16993856880) .empty)) (.node 17692234560 (.node 17575838280 (.leaf 17459442000) (.leaf 17602698960)) (.node 17847429600 (.leaf 17769832080) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 16661296080 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 15829894080 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 13734761040 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 9078909840 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 18637098480 (.node 18099621540 (.node 17991539280 (.leaf 17983225260) (.leaf 18058051440)) (.node 18390612240 (.leaf 18274215960) (.leaf 18507008520))) (.node 18778599840 (.node 18652503870 (.leaf 18641311920) (.leaf 18701002320)) (.node 18993134160 (.leaf 18856197360) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 19885385520 (.node 19438178760 (.node 19388294640 (.leaf 19355038560) (.leaf 19421550720)) (.node 19787367600 (.leaf 19679924880) .empty)) (.node 20652025680 (.node 20301961680 (.leaf 20252952720) (.leaf 20485745280)) (.node 20718537840 (.leaf 20660339700) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 19321782480 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 21446014590 (.node 21074573520 (.node 20851562160 (.leaf 20785050000) (.leaf 20951330400)) (.node 21434822640 (.leaf 21184122960) .empty)) (.node 22082037120 (.node 21757150800 (.leaf 21649708080) (.leaf 21998896920)) (.node 44308183920 (.leaf 22115293200) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 45045360360 (.node 44696171520 (.node 44463378960 (.leaf 44385781440) (.leaf 44561396880)) (.node 44928964080 (.leaf 44783468730) .empty)) (.node 45336351060 (.node 45161756640 (.leaf 45072221040) (.leaf 45328037040)) (.node 45452747340 (.leaf 45394549200) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 44355936240 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 20776735980 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 46122025950 (.node 45860134320 (.node 45627341760 (.leaf 45527573520) (.leaf 45750584880)) (.node 46110834000 (.leaf 46106620560) .empty)) (.node 46758048480 (.node 46433162160 (.leaf 46325719440) (.leaf 46674908280)) (.node 46824560640 (.leaf 46791304560) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 47955267360 (.node 47460583170 (.node 47149446960 (.leaf 46907700840) (.leaf 47256889680)) (.node 47832024240 (.leaf 47722474800) .empty)) (.node 48246258060 (.node 48129861780 (.leaf 48121547760) (.leaf 48188059920)) (.node 48420852480 (.leaf 48254572080) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 46857816720 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 49551559200 (.node 49226672880 (.node 49002833880 (.leaf 48653645040) (.leaf 49119230160)) (.node 49518303120 (.leaf 49468419000) .empty)) (.node 50265285840 (.node 50050400400 (.leaf 49584815280) (.leaf 50254093890)) (.node 50399589240 (.leaf 50269499280) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 51136765680 (.node 50923372500 (.node 50848546320 (.leaf 50625534960) (.leaf 50915058480)) (.node 51059168160 (.leaf 50981570640) .empty)) (.node 51447155760 (.node 51303898800 (.leaf 51214363200) (.leaf 51330759480)) (.node 51679948320 (.leaf 51592651110) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 50515985520 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 48604636080 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 45461061360 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 52261929720 (.node 52145533440 (.node 52020183600 (.leaf 51990338400) (.leaf 52067935920)) (.node 52245301680 (.leaf 52231299120) .empty)) (.node 52345069920 (.node 52311813840 (.leaf 52278557760) (.leaf 52342511760)) (.node 52378326000 (.leaf 52350938640) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 53309496240 (.node 52999106160 (.node 52843911120 (.leaf 52706974320) (.leaf 52921508640)) (.node 53193099960 (.leaf 53058796560) .empty)) (.node 53708569200 (.node 53600486940 (.leaf 53575544880) (.leaf 53642057040)) (.node 53775081360 (.leaf 53716883220) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 52647875280 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 54706251600 (.node 54240666480 (.node 54097409520 (.leaf 54007873920) (.leaf 54124270200)) (.node 54473459040 (.leaf 54386161830) .empty)) (.node 55005556320 (.node 54861446640 (.leaf 54788413680) (.leaf 54939044160)) (.node 55055440440 (.leaf 55038812400) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 55792616880 (.node 55327031760 (.node 55144449360 (.leaf 55136022480) (.leaf 55171836720)) (.node 55724719050 (.leaf 55637421840) .empty)) (.node 56174635440 (.node 55986610680 (.leaf 55870214400) (.leaf 56103006960)) (.node 56274538320 (.leaf 56258202000) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 55072068480 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 53930276400 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 56684988360 (.node 56502079920 (.node 56393997660 (.leaf 56369055600) (.leaf 56435567760)) (.node 56568592080 (.leaf 56510393940) .empty)) (.node 56869853040 (.node 56723787120 (.leaf 56691114480) (.leaf 56801384640)) (.node 56917780920 (.leaf 56890920240) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 57654957360 (.node 57225888720 (.node 57189372240 (.leaf 57063276270) (.leaf 57213248400)) (.node 57499762320 (.leaf 57266969760) .empty)) (.node 57832323120 (.node 57765810960 (.leaf 57732554880) (.leaf 57799067040)) (.node 57929533200 (.leaf 57848951160) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 57034177200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 59071112100 (.node 58663725120 (.node 58430932560 (.leaf 58251861360) (.leaf 58586127600)) (.node 58968146160 (.leaf 58896517680) .empty)) (.node 59229078480 (.node 59162566320 (.leaf 59096054160) (.leaf 59187508380)) (.node 59362102800 (.leaf 59307328080) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 60060480480 (.node 59827687920 (.node 59663363760 (.leaf 59594895360) (.leaf 59672492880)) (.node 60006759120 (.leaf 59856786990) .empty)) (.node 60448468080 (.node 60317777520 (.leaf 60293273040) (.leaf 60409669320)) (.node 60526065600 (.leaf 60492809520) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 33 53 17692234560) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 59517297840 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 57965347440 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 56302543440 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 51912740880 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 17925027120 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 33 53 17692234560) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (33 * maximumGapScale : ℕ) 21
      (53 * (maximumGapScale / 10) : ℕ) 46325719440 =
      [0, 1396755360, 1396755360, 6052606560, 8380532160, 11639628000, 18157819680, 18157819680, 25607181600, 43299416160, 43299416160, 46092926880, 48886437600, 53542288800, 57266969760, 62853991200, 68906597760, 69837768000, 69837768000, 71700108480, 74493619200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 33 53 46325719440 = 17692234560 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 33 53 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 33 53 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 33 53 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 33 53 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 33 53 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 33 53 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 33 53 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 33 53 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 33 53 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 33 53 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 33 53 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 33 53 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 33 53 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 33 53 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 33 53 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 33 53 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 33 53 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 33 53 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 33 53 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 33 53 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 33 53 20 phases = true := by
  decide +kernel

theorem exactSample_33_53 :
    ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((53 : ℕ) : ℝ)/10) =
      ((17692234560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 33 53 (by decide) 17692234560 46325719440 phases ?_ phasesBound witnessGap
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
