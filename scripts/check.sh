#!/bin/sh
set -eu

: "${TLA2TOOLS_JAR:?Set TLA2TOOLS_JAR to the absolute path to tla2tools.jar}"
cd "$(dirname "$0")/.."
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
trap 'exit 1' HUP INT TERM

for proof in lean/*.lean; do
    lean "$proof"
    printf 'Lean passed %s\n' "$proof"
done

run_tlc() {
    java -XX:+UseParallelGC -cp "$TLA2TOOLS_JAR" tlc2.TLC -workers 1 \
        -metadir "$scratch/$2" -config "tla/$2.cfg" "tla/$1.tla"
}

check() {
    module=$1
    negative_config=$2
    rejected_invariant=$3
    run_tlc "$module" "$module" > "$scratch/positive.log" 2>&1 || {
        cat "$scratch/positive.log"
        return 1
    }
    grep 'distinct states found' "$scratch/positive.log"

    code=0
    run_tlc "$module" "$negative_config" > "$scratch/negative.log" 2>&1 || code=$?
    if [ "$code" -ne 12 ] ||
        ! grep -Fxq -e "Error: Invariant $rejected_invariant is violated." \
            -e "Error: Invariant $rejected_invariant is violated by the initial state:" \
            "$scratch/negative.log"; then
        cat "$scratch/negative.log"
        return 1
    fi
    printf 'Expected counterexample for %s: %s\n' "$negative_config" "$rejected_invariant"
}

check LuaDynamicMetadata EagerInsert RejectedWriteIsAtomic
check LuaRouteMetadata ExplicitFallback ExplicitNamespaceIsExact
check LuaHistogramUnit WrongHistogramDefault OmittedUsesUnspecified
check EdfPrepick DoubleSelect ConservesOrder
check EdfOrdering ReverseTie FirstOnTie
check EdfWarmStart OmitResidual MatchesCycle
check EdfWeightedCutoff ExtraRound WithinBudget
check CounterLatch SplitLatch Conservation
check GaugeImport UnmaskedGauge ChildOnly
check GaugeAdjust SplitAdjust OnlyEndpoints
check RestartCounter OverwriteCounter Balanced
check GaugeCleanup ClearRetained CleanupResult
check StatNameSpans SingleAsSymbol RoundTrip
check LuaTimestamp FloorMillis ConsistentResolution
check LuaRouteSetup StickyMissingRoute CurrentSetup
check LuaVmCount ChargeReuse Balanced
check LuaStatsMutation MutateBeforeReject RejectedIsAtomic
check RecentLookups EvictNewest AgreesWithRecency
check HistogramTimespan RoundUpMicros SamplesMatchUnit
check CustomStatNamespace StripLastNamespace OnlyFirstComponent
check DeferredStats SkipWarmInitialization WarmCreationPreservesStats
check ExponentialBackoff StrictBackoffLimit WindowMatches
check ClosedInterval IgnoreLowerOffset WithinBounds
check PersistentMap ReplaceDuplicate LookupAgrees
check LowerBoundBackoff ExtendOddJitterWindow IntegerWindow
check CompiledStringMap SkipEmptyStringBucket LookupAgrees
check InlineMap ConfuseDefaultWithMissing SizeAgrees
check MetricCatalog LeaveStaleSinkEntry SinkMembership
check HistogramBuckets OverlapBoundary Conservation
check HistogramSettings StopAtMissingHistogramField PerFieldPrecedence
check OtelHistogramMerge OmitOverflowMerge CountAgrees
check OtelRequestBatch LateOtelBatchFlush RequestBound
check OtelTimestamps AdvanceTimeBeforeFlush WindowMatches
check OtelResourceRegistry OmitResourceAttributeSort UniqueResourceIds
check ScaledTimerQueue PushScaledTimerAtFront QueueWorks
check OverloadAction ReportLastOverloadTrigger MetricsMatchAction
check BufferWatermark InclusiveHighWatermark Hysteresis
check BufferMemoryAccount KeepOldMemoryAccountMembership MembershipMatches
check PriorityLoad DropPriorityLoadRemainder Conservation
check PrioritySelection ResetBeforeDegradedPriority MatchesTicketTable
check PriorityPanic KeepOldPanicFallback OneBudget
check GradientLimit SkipFinalGradientClamp Bounded
check MinRttProbe CountStaleProbeSamples MatchesProbe
check ConcurrencyAdmission IgnoreConcurrencyCasMismatch WithCapacity
check LocalityWeight CountExcludedLocalityHosts ExpectedRatio
check ZoneResidual InclusiveZoneResidualThreshold MatchesTicketTable
check StatsdBatch SkipStatsdSeparatorBudget BufferedFits
check TcpStatsdFlush NestTcpStatsdHostLoop GaugeOrder
check TcpStatsdSlices SkipLargeTcpStatsdReservation SliceBounds
check StatsdHistogramUnits TruncateScaledStatsdTimer MatchesUnits
check StatsdHistogramUnits NarrowTcpStatsdRaw MatchesUnits
check StatsdTags KeepShadowedStatsdTag Membership
check StatsMatcher RejectFastStatsInclusion MatchesCombinedRules
check StatNameRemoval KeepAdjacentStatNameSpans Canonical
check DuplicateTagExtraction RememberFailedTagExtractor FirstSuccessful
check FixedTagRegistration AllowBootstrapTagOverride FirstOccurrence
check OrcaWeightFallback OrcaUpperMiddleOnly MatchesMedian
check OrcaUtilization IgnoreOrcaNamedPreference FollowsPreference
check OrcaOobSessions CountDuplicateOrcaSession GaugeMatches
check OrcaReportLifecycle KeepExpiredOrcaEpoch MatchesRefresh
check OrcaReportConcurrency SplitOrcaReportState HasSerialOutcome
check LocalityRemoteProbe SplitRemoteProbeEqually Proportional
check LocalityUtilizationHistory RememberLocalityByPosition MatchesIdentity
check LocalitySamplingEndpoint RoundToLastLocality PositivePreference
check PreconnectDrawReplay KeepStashedDrawsOnPriorityUpdate PendingMatches
check LocalitySnapshotProjection KeepIndexCacheOnMembershipChange MatchesLiveOrder
check LocalityChildMembership SkipChildEmptyDeltaUpdate AttributesCurrent
check LeastRequestCount WrapLeastRequestPendingCount MatchesBoundedSum
check LeastRequestSelection KeepOldLeastRequestTieCount TieCountMatches
check LeastRequestWeightFloor ReturnZeroLeastRequestWeight Positive
check SlowStartWeight IgnoreSlowStartMinimumWeight MinimumPreserved
check SlowStartTracking IgnoreExistingSlowStartTimestamp NoFalseFastPath
check SlowStartRebuild KeepDrawsAfterSlowStartRebuild PicksUseCurrentGeneration
check RetryBudgetWindow DropEmptyRetryBudgetSlots MatchesWindow
check RetryBudgetPercentage DivideRetryBudgetBeforeProduct WholeBlocksRetainPercent
check ResourceAdmissionBound AdmitCircuitBreakerAtCapacity ExposureBound
check ResourceLimitChange PermitClosedResourceAdmission ClosedExposureBound
check ResourceGuardOwnership CopyResourceGuardWithoutCharge OwnerCounts
