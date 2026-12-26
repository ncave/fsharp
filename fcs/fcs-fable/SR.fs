//------------------------------------------------------------------------
// From SR.fs
//------------------------------------------------------------------------

namespace FSharp.Compiler

module SR =
    let GetString (name: string) =
        match SR.Resources.resources.TryGetValue(name) with
        | true, value -> value
        | _ -> "Missing FSStrings error message for: " + name

module FSComp =
    module SR =
        let GetTextOpt (name: string) =
            match SR.Resources.resources.TryGetValue(name) with
            | true, value -> Some value
            | _ -> None

module DiagnosticMessage =
    type ResourceString<'T>(sfmt: string, fmt: Printf.StringFormat<'T>) =
        member x.Format =
            let separator = "\u0000"
            let specs = fmt.Value.Split('%')
                        |> Array.filter (fun s -> String.length s > 0)
                        |> Array.map (fun s -> "%" + s)
            let format (args: string) =
                let args = if specs.Length = 0 then [||] else args.Split([| separator |], System.StringSplitOptions.None)
                System.String.Format(sfmt, args |> Array.map box)
            Printf.ksprintf format (Printf.StringFormat<'T>(String.concat separator specs))

    let postProcessString (s: string) =
        s.Replace("\\n","\n").Replace("\\t","\t")

    let DeclareResourceString (messageID: string, fmt: Printf.StringFormat<'T>) =
        let messageString = SR.GetString(messageID) |> postProcessString
        ResourceString<'T>(messageString, fmt)
