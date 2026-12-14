import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 967926960 (.node 532097280 (.node 465585120 (.node 232792560 (.leaf 190466640) .empty) (.leaf 529074000)) (.node 698377680 (.leaf 543182640) (.leaf 867681360))) (.node 1230474960 (.node 1112231120 (.leaf 1008767760) (.leaf 1163962800)) (.node 1454953500 (.leaf 1396755360) (.leaf 1474352880))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2095133040 (.node 1681279600 (.node 1563035760 (.leaf 1551950400) (.leaf 1629547920)) (.node 1862340480 (.leaf 1729316160) (.leaf 1895596560))) (.node 2593974240 (.node 2462700240 (.leaf 2250328080) (.leaf 2534852320)) (.node 2819376560 (.leaf 2793510720) (.leaf 2926535040))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1513151640 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3491888400 (.node 3181498320 (.node 3103900800 (.node 3084501420 (.leaf 3026303280) .empty) (.leaf 3142699560)) (.node 3280258800 (.leaf 3259095840) (.leaf 3388425040))) (.node 3724680960 (.node 3624912720 (.leaf 3618866160) (.leaf 3672949280)) (.node 3791193120 (.leaf 3742588080) (.leaf 3850030800))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4423058640 (.node 4279801680 (.node 4172358960 (.leaf 4064916240) (.leaf 4190266080)) (.node 4296080880 (.leaf 4290034320) (.leaf 4387244400))) (.node 4655851200 (.node 4526522000 (.leaf 4494687120) (.leaf 4578253680)) (.node 4733448720 (.leaf 4714049340) (.leaf 4772247480))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3957473520 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2941651440 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5686789680 (.node 5133688560 (.node 5095570480 (.node 4988412000 (.leaf 4888643760) .empty) (.leaf 5121436320)) (.node 5354228880 (.leaf 5199033840) (.leaf 5664618960))) (.node 6185630880 (.node 6019350480 (.leaf 5819814000) (.leaf 6052606560)) (.node 6285399120 (.leaf 6233667440) (.leaf 6351911280))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6983776800 (.node 6628461840 (.node 6440594160 (.leaf 6401795400) (.leaf 6518191680)) (.node 6906179280 (.leaf 6708658320) (.leaf 6932045120))) (.node 7371764400 (.node 7050288960 (.leaf 7047265680) (.leaf 7061374320)) (.node 7385873040 (.leaf 7382849760) (.leaf 7449361920))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6362996640 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8081227440 (.node 7992544560 (.node 7724480400 (.leaf 7526959440) (.leaf 7914947040)) (.node 8063087760 (.leaf 8031343320) (.leaf 8070142080))) (.node 8380532160 (.node 8147739600 (.leaf 8089541460) (.leaf 8247507840)) (.node 8580068640 (.leaf 8413788240) (.leaf 8613324720))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9544494960 (.node 9299450160 (.node 9078909840 (.leaf 8768519760) (.leaf 9234104880)) (.node 9337568240 (.leaf 9311702400) (.leaf 9444726720))) (.node 9719089380 (.node 9660891240 (.leaf 9622092480) (.leaf 9699690000)) (.node 9831008880 (.leaf 9777287520) (.leaf 9854885040))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 8746349040 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7501093600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4811046240 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 10583107920 (.node 10153337040 (.node 10045894320 (.node 10010080080 (.leaf 9938451600) .empty) (.leaf 10137057840)) (.node 10368222480 (.leaf 10260779760) (.leaf 10475665200))) (.node 10808226000 (.node 10708457760 (.leaf 10641945600) (.leaf 10794223440)) (.node 10941250320 (.leaf 10814272560) (.leaf 11044713680))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 11562030480 (.node 11348637300 (.node 11290439160 (.leaf 11174042880) (.leaf 11329237920)) (.node 11484432960 (.leaf 11406835440) (.leaf 11491487280))) (.node 11898286400 (.node 11639628000 (.leaf 11613762160) (.leaf 11839164480)) (.node 12182810640 (.leaf 12105213120) (.leaf 12338005680))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 11152879920 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 12919987080 (.node 12751859120 (.node 12570798240 (.leaf 12537542160) (.leaf 12703822560)) (.node 12870102960 (.leaf 12803590800) (.leaf 12881188320))) (.node 13202663760 (.node 12978185220 (.leaf 12958785840) (.leaf 13036383360)) (.node 13320907600 (.leaf 13269175920) (.leaf 13465211760))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 14459004560 (.node 13967553600 (.node 13901041440 (.leaf 13889956080) (.leaf 13904064720)) (.node 14233602240 (.leaf 14200346160) (.leaf 14242672080))) (.node 14588333760 (.node 14549535000 (.leaf 14510736240) (.leaf 14581279440)) (.node 14665931280 (.leaf 14607733140) (.leaf 14743528800))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 13734761040 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 12467334880 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 15364308960 (.node 15098260320 (.node 14959985040 (.node 14931979920 (.leaf 14919886800) .empty) (.leaf 15028053040)) (.node 15258494160 (.leaf 15131516400) (.leaf 15264540720))) (.node 15919429680 (.node 15726430720 (.leaf 15597101520) (.leaf 15752296560)) (.node 16134315120 (.leaf 16026872400) (.leaf 16179082920))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 32765552820 (.node 32668555920 (.node 16295479200 (.leaf 16241757840) (.leaf 32616824240)) (.node 32739099120 (.leaf 32707354680) (.leaf 32746153440))) (.node 33077706480 (.node 32901348480 (.leaf 32823750960) (.leaf 33056543520)) (.node 33256080000 (.leaf 33089799600) (.leaf 33289336080))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 16217881680 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 34292134800 (.node 33754921200 (.node 33444531120 (.leaf 33422360400) (.leaf 33522128640)) (.node 33910116240 (.leaf 33884250400) (.leaf 34184692080))) (.node 34375701360 (.node 34298103840 (.leaf 34294019760) (.leaf 34336902600)) (.node 34399577520 (.leaf 34395100740) (.leaf 34453298880))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 35484237360 (.node 34936791120 (.node 34721905680 (.leaf 34614462960) (.leaf 34829348400)) (.node 35317956960 (.leaf 35151676560) (.leaf 35384469120))) (.node 35720725040 (.node 35617261680 (.leaf 35490283920) (.leaf 35650517760)) (.node 35816798160 (.leaf 35788793040) (.leaf 35828891280))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 34507020240 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 33315201920 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 14898723840 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 9906616720 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 36315639360 (.node 36167498640 (.node 36082846800 (.node 36005249280 (.leaf 35966450520) .empty) (.leaf 36160444320)) (.node 36238041840 (.leaf 36199243080) (.leaf 36289773520))) (.node 36781224480 (.node 36515175840 (.leaf 36506106000) (.leaf 36548431920)) (.node 36847736640 (.leaf 36844713360) (.leaf 36858822000))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 37867589760 (.node 37712394720 (.node 37479602160 (.leaf 37427870480) (.leaf 37546114320)) (.node 37789992240 (.leaf 37770592860) (.leaf 37828791000))) (.node 38211235920 (.node 37945187280 (.leaf 37878675120) (.leaf 37996918960)) (.node 38459781360 (.leaf 38281443200) (.leaf 38565967440))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 37014017040 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 39264345120 (.node 39109150080 (.node 38909613600 (.leaf 38850491680) (.leaf 38918683440)) (.node 39186747600 (.leaf 39135015920) (.leaf 39257290800))) (.node 39458338920 (.node 39400140780 (.leaf 39341942640) (.leaf 39419540160)) (.node 39607991280 (.leaf 39595898160) (.leaf 39704064400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 40487998320 (.node 40040320320 (.node 39940552080 (.leaf 39934505520) (.leaf 39954554640)) (.node 40273112880 (.leaf 40106832480) (.leaf 40380555600))) (.node 40842161360 (.node 40702883760 (.leaf 40595441040) (.leaf 40810326480)) (.node 40917769200 (.leaf 40893893040) (.leaf 40971490560))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 39807527760 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 38643564960 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 41514673200 (.node 41204283120 (.node 41087886840 (.node 41049088080 (.leaf 41029688700) .empty) (.leaf 41126685600)) (.node 41411209840 (.leaf 41304051360) (.leaf 41437075680))) (.node 42109587520 (.node 41980258320 (.leaf 41669868240) (.leaf 42002429040)) (.node 42168709440 (.leaf 42135453360) (.leaf 42334989840))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 42717434760 (.node 42659236620 (.node 42601038480 (.leaf 42501270240) (.leaf 42625542960)) (.node 42678636000 (.leaf 42667550640) (.leaf 42685690320))) (.node 43221818640 (.node 42833831040 (.leaf 42756233520) (.leaf 43024297680)) (.node 43299416160 (.leaf 43247684480) (.leaf 43362905040))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 42368245920 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 44120316240 (.node 43842598800 (.node 43701512400 (.leaf 43377013680) (.leaf 43765001280)) (.node 43997793840 (.leaf 43946062160) (.leaf 44040119760))) (.node 44346982680 (.node 44288784540 (.leaf 44230586400) (.leaf 44308183920)) (.node 44396866800 (.leaf 44385781440) (.leaf 44463378960))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 45760366080 (.node 44928964080 (.node 44696171520 (.leaf 44563147200) (.leaf 44729427600)) (.node 45627341760 (.leaf 45084159120) (.leaf 45653207600))) (.node 46015329360 (.node 45937731840 (.leaf 45860134320) (.leaf 45976530600)) (.node 46114089840 (.leaf 46092926880) (.leaf 46170524400))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 44515110640 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 43365928320 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 41025211920 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 46625024160 (.node 46468976400 (.node 46452697200 (.node 46361533680 (.leaf 46325719440) .empty) (.leaf 46458743760)) (.node 46558512000 (.leaf 46506780320) (.leaf 46576419120))) (.node 46957584960 (.node 46791304560 (.leaf 46683861840) (.leaf 46898747280)) (.node 47024097120 (.leaf 47006190000) (.leaf 47075828800))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 47567279760 (.node 47360353040 (.node 47129911920 (.leaf 47123865360) (.leaf 47256889680)) (.node 47468519280 (.leaf 47412084720) (.leaf 47489682240))) (.node 47722474800 (.node 47644877280 (.leaf 47606078520) (.leaf 47664276660)) (.node 47929401520 (.leaf 47822243040) (.leaf 47955267360))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 47113632720 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 49119230160 (.node 48853181520 (.node 48498450000 (.leaf 48286077840) (.leaf 48653645040)) (.node 49019461920 (.leaf 48886437600) (.leaf 49067498480))) (.node 49274425200 (.node 49196827680 (.leaf 49185742320) (.leaf 49235626440)) (.node 49352022720 (.leaf 49293824580) (.leaf 49518303120))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 50515985520 (.node 50205595440 (.node 49740010320 (.leaf 49636546960) (.leaf 49881096720)) (.node 50219704080 (.leaf 50216680800) (.leaf 50283192960))) (.node 50896918800 (.node 50748778080 (.leaf 50558311440) (.leaf 50865174360)) (.node 50915058480 (.leaf 50903973120) (.leaf 50923372500))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 49584815280 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 48154803840 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 51580180080 (.node 51247619280 (.node 51214363200 (.node 51059168160 (.leaf 50981570640) .empty) (.leaf 51235526160)) (.node 51447155760 (.leaf 51413899680) (.leaf 51473021600))) (.node 52042070080 (.node 51679948320 (.leaf 51602350800) (.leaf 51912740880)) (.node 52145533440 (.leaf 52067935920) (.leaf 52278557760))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 52664839920 (.node 52533521040 (.node 52455923520 (.leaf 52451839440) (.leaf 52494722280)) (.node 52557397200 (.leaf 52552920420) (.leaf 52611118560))) (.node 52879725360 (.node 52740447760 (.leaf 52688716080) (.leaf 52772282640)) (.node 53094610800 (.leaf 52987168080) (.leaf 53202053520))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 52449954480 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 53974617840 (.node 53648103600 (.node 53542288800 (.leaf 53475776640) (.leaf 53642057040)) (.node 53808337440 (.leaf 53775081360) (.leaf 53878544720))) (.node 54182468340 (.node 54124270200 (.leaf 53986710960) (.leaf 54163068960)) (.node 54318264000 (.leaf 54240666480) (.leaf 54325318320))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 55171836720 (.node 54672995520 (.node 54473459040 (.leaf 54447593200) (.leaf 54663925680)) (.node 55016641680 (.leaf 54939044160) (.leaf 55122827760))) (.node 55703934000 (.node 55585690160 (.leaf 55301165920) (.leaf 55637421840)) (.node 55792616880 (.leaf 55753818120) (.leaf 55870214400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 34 39 18490380480) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 54395861520 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 53309496240 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 50957066160 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 46222256080 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 35850054240 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 34 39 18490380480) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (34 * maximumGapScale : ℕ) 21
      (39 * (maximumGapScale / 10) : ℕ) 48853181520 =
      [0, 3658168800, 4655851200, 5986094400, 9178678080, 12171725280, 13235919840, 21217379040, 24276938400, 26205791040, 28267668000, 28267668000, 46758048480, 55072068480, 57067433280, 57399994080, 60126992640, 61191187200, 68374500480, 69372182880, 73828497600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 34 39 48853181520 = 18490380480 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 34 39 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 34 39 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 34 39 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 34 39 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 34 39 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 34 39 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 34 39 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 34 39 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 34 39 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 34 39 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 34 39 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 34 39 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 34 39 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 34 39 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 34 39 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 34 39 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 34 39 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 34 39 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 34 39 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 34 39 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 34 39 20 phases = true := by
  decide +kernel

theorem exactSample_34_39 :
    ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((39 : ℕ) : ℝ)/10) =
      ((18490380480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 34 39 (by decide) 18490380480 48853181520 phases ?_ phasesBound witnessGap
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
