import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 903782880 (.node 199536480 (.node 133024320 (.node 116396280 (.leaf 24504480) .empty) (.leaf 166280400)) (.node 310390080 (.leaf 232792560) (.leaf 338607360))) (.node 1533692160 (.node 1293292000 (.node 1163962800 (.leaf 1086365280) .empty) (.leaf 1500218720)) (.node 1823541720 (.leaf 1540012320) (.leaf 1939938000))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3259095840 (.node 2735312580 (.node 2660486400 (.node 2618916300 (.leaf 2593974240) .empty) (.leaf 2726998560)) (.node 3000437440 (.leaf 2793510720) (.leaf 3207364160))) (.node 3682355040 (.node 3530687160 (.leaf 3473981280) (.leaf 3647083440)) (.node 3986572590 (.leaf 3724680960) (.leaf 4190266080))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2017535520 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5254460640 (.node 5121436320 (.node 4765400640 (.node 4655851200 (.leaf 4571199360) .empty) (.leaf 4914509600)) (.node 5221204560 (.leaf 5187948480) (.leaf 5237832600))) (.node 5407950240 (.node 5354228880 (.leaf 5287716720) (.leaf 5395309920)) (.node 5460043680 (.leaf 5431826400) (.leaf 6207801600))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7216569360 (.node 6714227520 (.node 6621655040 (.node 6489092610 (.leaf 6348888000) .empty) (.leaf 6661448640)) (.node 6944978040 (.leaf 6828581760) (.leaf 7138971840))) (.node 7498370880 (.node 7341919200 (.leaf 7237732320) (.leaf 7475227760)) (.node 7740352620 (.leaf 7715410560) (.leaf 7781922720))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6285399120 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4500656160 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9182373200 (.node 8535727200 (.node 8070142080 (.node 7914947040 (.leaf 7856748900) .empty) (.leaf 8328800480)) (.node 8652123480 (.leaf 8595417600) (.leaf 8846117280))) (.node 9777287520 (.node 9311702400 (.node 9275888160 (.leaf 9256927680) .empty) (.leaf 9692635680)) (.node 10035945920 (.leaf 9886836960) (.leaf 10242872640))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 11470324320 (.node 10581480000 (.node 10359268920 (.node 10342640880 (.leaf 10309384800) .empty) (.leaf 10529386560)) (.node 10889518640 (.leaf 10708457760) (.leaf 11406835440))) (.node 11950018080 (.node 11610528930 (.leaf 11484432960) (.leaf 11743091360)) (.node 12338005680 (.leaf 12066414360) (.leaf 12359168640))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 10276128720 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 13269175920 (.node 12903359040 (.node 12836846880 (.node 12770334720 (.leaf 12745392660) .empty) (.leaf 12861788940)) (.node 13191578400 (.leaf 13118545440) (.leaf 13248012960))) (.node 13967553600 (.node 13657163520 (.leaf 13450236800) (.leaf 13748454720)) (.node 14188093920 (.leaf 14113048950) (.leaf 14397324480))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15480705240 (.node 15331052880 (.node 15157382240 (.node 14972237280 (.leaf 14898723840) .empty) (.leaf 15247912680)) (.node 15397565040 (.leaf 15364308960) (.leaf 15430821120))) (.node 16591760640 (.node 15829894080 (.leaf 15571235680) (.leaf 16331293440)) (.node 16615568970 (.leaf 16605869280) (.leaf 16864527680))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 14433138720 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 12463355520 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7848434880 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17891771040 (.node 17584791840 (.node 17480604960 (.node 17459442000 (.leaf 17278381120) .empty) (.leaf 17537039520)) (.node 17825258880 (.leaf 17610072480) (.leaf 17866828980))) (.node 18265262400 (.node 18024795360 (.node 17983225260 (.leaf 17958283200) .empty) (.leaf 18239981760)) (.node 18390612240 (.leaf 18369449280) (.leaf 18571673120))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20369349000 (.node 19518760800 (.node 19258293600 (.node 19244184960 (.leaf 18985526560) .empty) (.leaf 19438178760)) (.node 20147137920 (.leaf 20020160160) (.leaf 20199231360))) (.node 20692672000 (.node 20452489200 (.leaf 20419233120) (.leaf 20485745280)) (.node 21416915520 (.leaf 20951330400) (.leaf 21452729760))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18778599840 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 22602041280 (.node 22101599520 (.node 21882500640 (.node 21737005290 (.leaf 21661960320) .empty) (.leaf 22076494440)) (.node 22399817440 (.leaf 22192890720) (.leaf 22446103680))) (.node 22988265300 (.node 22880183040 (.leaf 22658475840) (.leaf 22946695200)) (.node 23079719520 (.leaf 23013207360) (.leaf 23253390160))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 24443218800 (.node 24106962880 (.node 23783639880 (.node 23512048560 (.leaf 23490885600) .empty) (.leaf 23900036160)) (.node 24365621280 (.leaf 24239525310) (.leaf 24379729920))) (.node 25320667680 (.node 25141596480 (.leaf 24960535600) (.leaf 25268574240)) (.node 25474157280 (.leaf 25374389040) (.leaf 25490785320))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23386698720 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 21471690240 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 26538351840 (.node 25963217280 (.node 25607181600 (.node 25573925520 (.leaf 25540669440) .empty) (.leaf 25814108320)) (.node 26157418560 (.leaf 26072766720) (.leaf 26227961760))) (.node 27197930760 (.node 26667681040 (.leaf 26593126560) (.leaf 27003936960)) (.node 27314327040 (.leaf 27254636640) (.leaf 27469522080))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 28711082400 (.node 28109701620 (.node 28001619360 (.node 27993305340 (.leaf 27935107200) .empty) (.leaf 28068131520)) (.node 28508135040 (.leaf 28134643680) (.leaf 28633484880))) (.node 29135826720 (.node 28905076200 (.leaf 28788679920) (.leaf 29021472480)) (.node 29228399200 (.leaf 29188605600) (.leaf 29360961630))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 27521253760 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 30495825360 (.node 30390010560 (.node 29824835040 (.node 29642252640 (.leaf 29564655120) .empty) (.leaf 29919970080)) (.node 30442104000 (.leaf 30418227840) (.leaf 30454744320))) (.node 30628849680 (.node 30595593600 (.leaf 30562337520) (.leaf 30612221640)) (.node 30935544640 (.leaf 30728617920) (.leaf 31122574560))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 32319367080 (.node 31863481650 (.node 31349398080 (.node 31278854880 (.leaf 31194203040) .empty) (.leaf 31659788160)) (.node 32167699200 (.leaf 32125373280) (.leaf 32202970800))) (.node 32849616800 (.node 32590958400 (.leaf 32376072960) (.leaf 32642690080)) (.node 33114741660 (.leaf 33056543520) (.leaf 33123055680))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 31142471360 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 29501166240 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25507413360 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17071454400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 34366001670 (.node 34026512520 (.node 33832518720 (.node 33638524920 (.leaf 33231137940) .empty) (.leaf 33910116240)) (.node 34316362080 (.leaf 34310041920) (.leaf 34349835520))) (.node 35511446880 (.node 34763688960 (.node 34686091440 (.leaf 34556762240) .empty) (.leaf 34946271360)) (.node 35617261680 (.leaf 35539664160) (.leaf 35650517760))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 37324407120 (.node 36470834400 (.node 36244010880 (.node 35733657960 (.leaf 35717029920) .empty) (.leaf 36400291200)) (.node 37246809600 (.leaf 36609693120) (.leaf 37289135520))) (.node 38119781700 (.node 37712394720 (.leaf 37393836480) (.leaf 38111467680)) (.node 38236177980 (.leaf 38177979840) (.leaf 38244492000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 35683773840 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 39885125280 (.node 39109150080 (.node 39031552560 (.node 38807889120 (.leaf 38643564960) .empty) (.leaf 39066824160)) (.node 39487437990 (.leaf 39431478240) (.leaf 39807527760))) (.node 40738698000 (.node 40622301720 (.leaf 40111948800) (.leaf 40705441920)) (.node 81871352640 (.leaf 81684322720) (.leaf 81891249440))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 83068145160 (.node 82612259730 (.node 82237034880 (.node 82098176160 (.leaf 82027632960) .empty) (.leaf 82408566240)) (.node 82916477280 (.leaf 82874151360) (.leaf 82951748880))) (.node 83747123460 (.node 83339736480 (.leaf 83124851040) (.leaf 83738809440)) (.node 83863519740 (.leaf 83805321600) (.leaf 83871833760))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 81942981120 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 38311004160 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 85434869520 (.node 84736491840 (.node 84658894320 (.node 84435230880 (.leaf 84270906720) .empty) (.leaf 84694165920)) (.node 85065140160 (.leaf 85058820000) (.leaf 85114779750))) (.node 86366039760 (.node 86249643480 (.node 85739290560 (.leaf 85512467040) .empty) (.leaf 86332783680)) (.node 86432551920 (.leaf 86399295840) (.leaf 86482436040))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 88860245760 (.node 88037913600 (.node 87617299770 (.node 87219612480 (.leaf 87149069280) .empty) (.leaf 87995587680)) (.node 88296848640 (.leaf 88073185200) (.leaf 88461172800))) (.node 88993270080 (.node 88926757920 (.leaf 88868559780) (.leaf 88984956060)) (.node 89710901280 (.leaf 89392343040) (.leaf 89780330640))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 86992788960 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 91487476080 (.node 90860726880 (.node 90633903360 (.node 90439909560 (.leaf 89857928160) .empty) (.leaf 90704446560)) (.node 91420963920 (.leaf 91371079800) (.leaf 91454220000))) (.node 92788375680 (.node 92418646320 (.leaf 92341048800) (.leaf 92738736090)) (.node 93078225240 (.leaf 92794695840) (.leaf 93194621520))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 94728664800 (.node 94048194240 (.node 93981682080 (.node 93915169920 (.leaf 93418284960) .empty) (.leaf 93989996100)) (.node 94462047680 (.leaf 94255120960) (.leaf 94513779360))) (.node 94979364480 (.node 94901766960 (.leaf 94785370680) (.leaf 94937038560)) (.node 95444949600 (.leaf 95241256110) (.leaf 95755339680))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 93272219040 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 89815602240 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 83938345920 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 96509144160 (.node 96376119840 (.node 95982163200 (.node 95962266400 (.leaf 95910534720) .empty) (.leaf 96169193120)) (.node 96475888080 (.leaf 96400624320) (.leaf 96492516120))) (.node 96662633760 (.node 96608912400 (.node 96575656320 (.leaf 96542400240) .empty) (.leaf 96649993440)) (.node 96714727200 (.leaf 96686509920) (.leaf 97184767680))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 98393655360 (.node 97876338560 (.node 97603571520 (.node 97540082640 (.leaf 97462485120) .empty) (.leaf 97669411840)) (.node 98199661560 (.leaf 97916132160) (.leaf 98316057840))) (.node 99036606240 (.node 98970094080 (.leaf 98471252880) (.leaf 98995036140)) (.node 99111432420 (.leaf 99103118400) (.leaf 99169630560))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 97279902720 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 100566385920 (.node 100023203280 (.node 99850101120 (.node 99790410720 (.leaf 99635215680) .empty) (.leaf 99906807000)) (.node 100100800800 (.leaf 100058474880) (.leaf 100362692430))) (.node 101141520480 (.node 100947319200 (.leaf 100876776000) (.leaf 101031971040)) (.node 101497556160 (.leaf 101290629440) (.leaf 101564068320))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 102583921440 (.node 101784070080 (.node 101730348720 (.node 101630580480 (.leaf 101613952440) .empty) (.leaf 101771429760)) (.node 101836163520 (.leaf 101807946240) (.leaf 102144202160))) (.node 102865212450 (.node 102725007840 (.leaf 102661518960) (.leaf 102739116480)) (.node 103204701600 (.leaf 102997774880) (.leaf 103321097880))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 101597324400 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 99583484000 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 104224554720 (.node 104025018240 (.node 103851347600 (.node 103718039040 (.leaf 103613852160) .empty) (.leaf 103874490720)) (.node 104116472460 (.leaf 104091530400) (.leaf 104158042560))) (.node 104640255720 (.node 104291066880 (.leaf 104232868740) (.leaf 104446261920)) (.node 104704920320 (.leaf 104658634080) (.leaf 104911847040))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 106153407360 (.node 105558493040 (.node 105222237120 (.node 105028243320 (.leaf 105003138240) .empty) (.leaf 105367732470)) (.node 105652008000 (.leaf 105633047520) (.leaf 105687822240))) (.node 106685504640 (.node 106618992480 (.leaf 106412065760) (.leaf 106652248560)) (.node 106735388760 (.leaf 106718760720) (.leaf 106905506400))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 104971537440 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 108839475360 (.node 108119211200 (.node 107846444160 (.node 107585976960 (.leaf 107084577600) .empty) (.leaf 107860552800)) (.node 108714125520 (.leaf 108326137920) (.leaf 108735288480))) (.node 109237908780 (.node 109146454560 (.leaf 109121512500) (.leaf 109212966720)) (.node 109494665280 (.leaf 109279478880) (.leaf 109567698240))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 110773444320 (.node 110240210080 (.node 110033283360 (.node 109826356640 (.leaf 109645295760) .empty) (.leaf 110124574560)) (.node 110489168790 (.leaf 110343673440) (.leaf 110512977120))) (.node 111533502080 (.node 111274843680 (.leaf 110809258560) (.leaf 111348357120)) (.node 111707172720 (.leaf 111624032520) (.leaf 111740428800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 61 98 32590958400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 109624132800 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 106957599840 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 103592689200 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 95825882880 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 33189567840 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 61 98 32590958400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (98 * (maximumGapScale / 10) : ℕ) 85434869520 =
      [0, 3259095840, 3957473520, 12570798240, 16761064320, 21882500640, 33754921200, 34918884000, 48653645040, 81244603440, 81244603440, 86133247200, 91720268640, 100100800800, 106386199920, 117560242800, 128501493120, 130131041040, 130363833600, 133855722000, 138511573200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 98 85434869520 = 32590958400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 61 98 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 61 98 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 61 98 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 61 98 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 61 98 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 61 98 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 61 98 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 61 98 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 61 98 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 61 98 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 61 98 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 61 98 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 61 98 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 61 98 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 61 98 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 61 98 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 61 98 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 61 98 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 61 98 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 61 98 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 61 98 20 phases = true := by
  decide +kernel

theorem exactSample_61_98 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((98 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 61 98 (by decide) 32590958400 85434869520 phases ?_ phasesBound witnessGap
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
